import Ricci5.KummerForcingSupremum
import Ricci5.KummerNonlinearPicardBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! All raw smooth Picard iterates stay in the positive cone and their
Hermitian Hessian energy is uniformly below any prescribed threshold
once the gluing radius is sufficiently small. -/
noncomputable section
open Set Function Filter Topology Metric MeasureTheory
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight Forms

theorem picard_positive_energy {α η : ℝ} (hα : 0<α) (hu : 368*α≤1) (hη : 0<η) :
    ∃ r H J : ℝ, 0<r ∧ 0<H ∧ 0<J ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ [MeasurableSpace Resolved] (μ : Measure Resolved) [IsFiniteMeasure μ]
        [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ] (u : ℕ → Resolved → ℝ),
        (∀ n, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (u n)) → u 0=(fun _ => 0) →
        (∀ n x, mongeLinear P (u (n+1)) x=scalarSeed P μ x-mongeDensity P (u n) 0 x) → ∀ n,
        PositivePotential P (u n) ∧ ∀ x, |mongeLinear P (u n) x|≤H*R^16 ∧
          |mongeDensity P (u n) 0 x|≤J*R^21 ∧ hessianEnergy P (u n) x<η^2 := by
  obtain ⟨r,M,hr,hM,iter⟩ := kummer_untruncated_picard hα hu
  obtain ⟨s,C,hs,hC,sup⟩ := scalar_forcing_supremum hα (by linarith only [hα,hu])
  obtain ⟨t,K,ht,hK,quad⟩ := global_quadratic_forcing hα hu
  let H := 2*C*M
  let J := C*K*(2*M)^2
  have ch : Continuous (fun R : ℝ => H*R^16+J*R^21) := by fun_prop
  have cj : Continuous (fun R : ℝ => (H*R^16)^2+2*(J*R^21)) := by fun_prop
  have ev₁ : ∀ᶠ R in 𝓝 (0:ℝ), H*R^16+J*R^21<1 := ch.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have ev₂ : ∀ᶠ R in 𝓝 (0:ℝ), (H*R^16)^2+2*(J*R^21)<η^2 := cj.continuousAt.eventually_lt continuousAt_const
    (by simpa using sq_pos_of_pos hη)
  obtain ⟨b,hb,inc⟩ := Metric.mem_nhds_iff.mp (ev₁.and ev₂)
  refine ⟨min (min r s) (min t b),H,J,lt_min (lt_min hr hs) (lt_min ht hb),
    by dsimp only [H]; positivity,by dsimp only [J]; positivity,?_⟩
  intro R hR P ha hS _ μ _ _ _ u smooth initial eqn n
  obtain ⟨rs,tb⟩ := lt_min_iff.mp hR.2
  obtain ⟨rr,ss⟩ := lt_min_iff.mp rs
  obtain ⟨tt,bb⟩ := lt_min_iff.mp tb
  have inside := inc (show R∈ball (0:ℝ) b by simpa [Real.dist_eq,abs_of_pos hR.1] using bb)
  change H*R^16+J*R^21<1 ∧ (H*R^16)^2+2*(J*R^21)<η^2 at inside
  have bd := (iter R ⟨hR.1,rr⟩ P ha hS μ u smooth initial eqn n).1
  have rp := hR.1
  have size : 0≤2*(M*R^26) := by positivity
  have qb := quad R ⟨rp,tt⟩ P ha hS (smooth n) size bd
  have lb (x) : |mongeLinear P (u n) x|≤H*R^16 :=
    (sup R ⟨rp,ss⟩ P ha hS bd x).trans_eq (by dsimp only [H]; field_simp [rp.ne'] <;> ring)
  have qv (x) : |mongeDensity P (u n) 0 x|≤J*R^21 :=
    (sup R ⟨rp,ss⟩ P ha hS qb x).trans_eq (by dsimp only [J]; field_simp [rp.ne'] <;> ring)
  refine ⟨positive_of_small_coefficients P (smooth n) (fun x => (add_le_add (lb x) (qv x)).trans_lt inside.1),
    fun x => ⟨lb x,qv x,?_⟩⟩
  have ls := pow_le_pow_left₀ (abs_nonneg _) (lb x) 2
  rw [sq_abs] at ls
  have low := (abs_le.mp (qv x)).1
  unfold hessianEnergy
  linarith only [show (mongeLinear P (u n) x)^2≤(H*R^16)^2 from ls,low,inside.2]

end Ricci5.Kummer.Variational
