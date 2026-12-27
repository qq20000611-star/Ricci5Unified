import Ricci5.KummerNonlinearPicardBounds
import Ricci5.KummerForcingSupremum

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform limits of the ordinary trace and determinant on the actual
compact resolution. The nonlinear determinant residual of iterate n is
exactly its next trace increment, with reversed sign. -/
noncomputable section
open Set Metric Function Filter Topology MeasureTheory
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight Forms

theorem geometric_uniform_field {X V : Type*} [PseudoMetricSpace V] [CompleteSpace V]
    (F : ℕ → X → V) {A : ℝ} (step : ∀ n x, dist (F n x) (F (n+1) x)≤A*(1/2:ℝ)^n) :
    ∃ v : X → V, TendstoUniformly F v atTop ∧ ∀ n x, dist (F n x) (v x)≤2*A*(1/2:ℝ)^n := by
  have q : (1/2:ℝ)<1 := by norm_num
  have cq (x : X) := cauchySeq_of_le_geometric (1/2:ℝ) A q (f:=fun n => F n x) (fun k => step k x)
  choose v hv using fun x => cauchySeq_tendsto_of_complete (cq x)
  have rate (n : ℕ) (x : X) : dist (F n x) (v x)≤2*A*(1/2:ℝ)^n := by
    have H := dist_le_of_le_geometric_of_tendsto (1/2:ℝ) A q (f:=fun k => F k x) (fun k => step k x) (hv x) n
    exact H.trans_eq (by ring)
  refine ⟨v,Metric.tendstoUniformly_iff.mpr ?_,rate⟩
  intro ε hε
  have lim : Tendsto (fun n : ℕ => 2*A*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=2*A)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) q)
  filter_upwards [lim.eventually_lt_const hε] with n hn
  intro x
  rw [dist_comm]
  exact (rate n x).trans_lt hn

theorem determinant_residual_is_trace_step (P : BackgroundScale) (g : Resolved → ℝ)
    (u : ℕ → Resolved → ℝ)
    (eqn : ∀ n x, mongeLinear P (u (n+1)) x=g x-mongeDensity P (u n) 0 x) (n : ℕ) (x : Resolved) :
    mongeDensity P (u n) 1 x-(1+g x)=mongeLinear P (u n) x-mongeLinear P (u (n+1)) x := by
  rw [eqn,mongeLinear]; ring

theorem picard_uniform_convergence {α : ℝ} (hα : 0<α) (hu : 368*α≤1) :
    ∃ r C : ℝ, 0<r ∧ 0<C ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ [MeasurableSpace Resolved] (μ : Measure Resolved) [IsFiniteMeasure μ]
        [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ] (u : ℕ → Resolved → ℝ),
        (∀ n, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (u n)) → u 0=(fun _ => 0) →
        (∀ n x, mongeLinear P (u (n+1)) x=scalarSeed P μ x-mongeDensity P (u n) 0 x) →
        ∃ v : Resolved → ℝ, Continuous v ∧ TendstoUniformly (fun n => mongeLinear P (u n)) v atTop ∧
          TendstoUniformly (fun n => mongeDensity P (u n) 1) (fun x => 1+scalarSeed P μ x) atTop ∧
          ∀ n x, |mongeLinear P (u n) x-v x|≤2*(C*R^16)*(1/2:ℝ)^n ∧
            |mongeDensity P (u n) 1 x-(1+scalarSeed P μ x)|≤(C*R^16)*(1/2:ℝ)^n := by
  obtain ⟨r,M,hr,hM,it⟩ := kummer_untruncated_picard hα hu
  obtain ⟨s,C,hs,hC,sup⟩ := scalar_forcing_supremum hα (by linarith only [hu,hα])
  refine ⟨min r s,C*M,lt_min hr hs,mul_pos hC hM,?_⟩
  intro R hR P ha hS _ μ _ _ _ u smooth initial eqn
  obtain ⟨rr,rs⟩ := lt_min_iff.mp hR.2
  let L (n : ℕ) := mongeLinear P (u n)
  let A := (C*M)*R^16
  have inc (n : ℕ) (x : Resolved) : dist (L n x) (L (n+1) x)≤A*(1/2:ℝ)^n := by
    rw [dist_comm,Real.dist_eq]
    have bd := (it R ⟨hR.1,rr⟩ P ha hS μ u smooth initial eqn n).2
    exact (sup R ⟨hR.1,rs⟩ P ha hS bd x).trans_eq (by dsimp only [A]; field_simp [hR.1.ne'] <;> ring)
  obtain ⟨v,lim,rate⟩ := geometric_uniform_field L inc
  have res (n : ℕ) (x : Resolved) : |mongeDensity P (u n) 1 x-(1+scalarSeed P μ x)|≤A*(1/2:ℝ)^n := by
    rw [determinant_residual_is_trace_step P _ u eqn]
    exact inc n x
  refine ⟨v,lim.continuous ((Eventually.of_forall (fun n => (mongeLinear_smooth P (smooth n)).continuous)).frequently),lim,?_,
    fun n x => ⟨rate n x,res n x⟩⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have cv : Tendsto (fun n : ℕ => A*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=A)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num))
  filter_upwards [cv.eventually_lt_const hε] with n hn
  intro x
  rw [dist_comm,Real.dist_eq]
  exact (res n x).trans_lt hn

end Ricci5.Kummer.Variational
