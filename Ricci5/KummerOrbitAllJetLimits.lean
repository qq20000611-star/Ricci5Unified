import Ricci5.KummerOrbitAllInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


variable {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {B : ι → C2 → F}

theorem UniformJetSup.lip {k : ℕ} (bd : UniformJetSup B (k+1))
    (sm : ∀ i, ContDiffOn ℝ ∞ (B i) modeBall)
    {R : ℝ} (hr : R ∈ Ioo (0:ℝ) (1/2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j ≤ k, ∀ i, ∀ x ∈ ball (0:C2) R, ∀ y ∈ ball (0:C2) R,
      dist (iteratedFDeriv ℝ j (B i) x) (iteratedFDeriv ℝ j (B i) y) ≤ D * dist x y := by
  obtain ⟨D,_,h⟩ := bd R hr
  have sub : ball (0:C2) R ⊆ modeBall := ball_subset_ball hr.2.le
  refine ⟨Real.sqrt D,Real.sqrt_nonneg _,?_⟩
  intro j hj i x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  apply (convex_ball (0:C2) R).norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (f:=iteratedFDeriv ℝ j (B i)) (C:=Real.sqrt D) ?_ ?_ hy hx
  · intro z hz
    exact ((sm i).contDiffAt (isOpen_ball.mem_nhds (sub hz))).differentiableAt_iteratedFDeriv
      (m:=j) (by exact_mod_cast (WithTop.coe_lt_top j))
  · intro z hz
    rw [norm_fderiv_iteratedFDeriv]
    apply multi_norm_of_unit_ball
    intro v hv
    obtain ⟨u,hu,le,e⟩ := smooth_direction_list isOpen_ball (sm i) v hv
    rw [e _ (sub hz)]
    exact Real.le_sqrt_of_sq_le (h i u hu (by omega) z (ball_subset_closedBall hz))

variable [CompleteSpace F]

theorem uniform_jet_limit {k : ℕ} (bd : UniformJetSup B (k+1))
    (sm : ∀ i, ContDiffOn ℝ ∞ (B i) modeBall)
    {v : ℕ → ι} {w : ι} (cv : ∀ y ∈ modeBall, Tendsto (fun n => B (v n) y) atTop (𝓝 (B w y)))
    {y : C2} (hy : y ∈ modeBall) {r : ℕ → C2} (hr : Tendsto r atTop (𝓝 y)) :
    Tendsto (fun n => iteratedFDeriv ℝ k (B (v n)) (r n)) atTop (𝓝 (iteratedFDeriv ℝ k (B w) y)) := by
  obtain ⟨R,yr,lt⟩ := exists_between (show dist y 0 < 1/2 from mem_ball.mp hy)
  let U := ball (0:C2) R
  have op : IsOpen U := isOpen_ball
  have sub : U ⊆ modeBall := ball_subset_ball lt.le
  have yu : y ∈ U := mem_ball.mpr yr
  obtain ⟨L,lp,lip⟩ := bd.lip sm (R:=R) ⟨dist_nonneg.trans_lt yr,lt⟩
  have step (i : ℕ) (hi : i < k)
      (h : TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ i (B (v n)))
        (iteratedFDeriv ℝ i (B w)) atTop U) :=
    lip_derivative_limit op lp (fun n a ha =>
      ((sm (v n)).contDiffAt (isOpen_ball.mem_nhds (sub ha))).differentiableAt_iteratedFDeriv
        (m:=i) (by exact_mod_cast (WithTop.coe_lt_top i))) (by
          intro n a ha b hb
          rw [fderiv_iteratedFDeriv,Function.comp_apply,Function.comp_apply,
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => C2) F).isometry.dist_eq]
          exact lip (i+1) hi (v n) a ha b hb) h
  have lim (i : ℕ) (hi : i ≤ k) :
      TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ i (B (v n)))
        (iteratedFDeriv ℝ i (B w)) atTop U := by
    induction i with
    | zero =>
      apply lip_local_limit op lp (fun n => lip 0 hi (v n))
      intro a ha
      exact ((continuousMultilinearCurryFin0 ℝ C2 F).symm.continuous.tendsto _).comp (cv a (sub ha))
    | succ i ih =>
      apply lip_local_limit op lp (fun n => lip _ hi (v n))
      intro a ha
      exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => C2) F).symm.continuous.tendsto
        _).comp ((step i hi (ih (by omega))).2 a ha)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have h : Tendsto (fun n => L * dist (r n) y) atTop (𝓝 0) := by
    simpa using (hr.dist (tendsto_const_nhds (x:=y))).const_mul L
  filter_upwards [hr.eventually (op.mem_nhds yu),h.eventually (gt_mem_nhds (half_pos ep)),
    Metric.tendsto_nhds.mp ((lim k le_rfl).tendsto_at yu) _ (half_pos ep)] with n hn hb hc
  exact lt_of_le_of_lt (dist_triangle _ (iteratedFDeriv ℝ k (B (v n)) y) _)
    ((add_lt_add ((lip k le_rfl (v n) _ hn _ yu).trans_lt hb) hc).trans_eq (add_halves ε))


theorem local_jet_continuous {f : Labels × C2 → F} {d : ℝ}
    (ct : ContinuousOn f (ball (0:Labels) d ×ˢ modeBall))
    (sm : ∀ u ∈ ball (0:Labels) d, ContDiffOn ℝ ∞ (fun x => f (u,x)) modeBall)
    (bd : ∀ a < d, ∀ k : ℕ, UniformJetSup (fun i : closedBall (0:Labels) a => fun y => f (i.val,y)) k)
    (k : ℕ) : ContinuousOn (fun z : Labels × C2 =>
      iteratedFDeriv ℝ k (fun y => f (z.1,y)) z.2) (ball (0:Labels) d ×ˢ modeBall) := by
  intro z hz
  obtain ⟨a,lt,ha⟩ := exists_between (show dist z.1 0 < d from mem_ball.mp hz.1)
  have sub : closedBall (0:Labels) a ⊆ ball (0:Labels) d := closedBall_subset_ball ha
  apply tendsto_of_subseq_tendsto
  intro b hb
  have lim := hb.mono_right nhdsWithin_le_nhds
  have l : Tendsto (Prod.fst ∘ b) atTop (𝓝 z.1) := continuous_fst.continuousAt.tendsto.comp lim
  obtain ⟨ψ,m,h⟩ := Tendsto.subseq_mem (V:=fun _ => ball (0:Labels) a)
    (fun _ => isOpen_ball.mem_nhds (mem_ball.mpr lt)) l
  let v : ℕ → closedBall (0:Labels) a := fun n => ⟨(b (ψ n)).1,ball_subset_closedBall (h n)⟩
  let w : closedBall (0:Labels) a := ⟨z.1,ball_subset_closedBall (mem_ball.mpr lt)⟩
  have cv (x) (hx : x ∈ modeBall) : Tendsto (fun n => f ((v n).val,x)) atTop (𝓝 (f (w.val,x))) := by
    have t := ct.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      (show (z.1,x) ∈ ball (0:Labels) d ×ˢ modeBall from ⟨hz.1,hx⟩))
    exact t.tendsto.comp ((l.comp m.tendsto_atTop).prodMk_nhds tendsto_const_nhds)
  exact ⟨ψ,uniform_jet_limit (v:=v) (w:=w) (bd a ha (k+1))
    (fun i => sm _ (sub i.property)) cv hz.2 (r:=Prod.snd ∘ b ∘ ψ)
    (continuous_snd.continuousAt.tendsto.comp (lim.comp m.tendsto_atTop))⟩

end Ricci5.Kummer.Forms.IndependentMarking
