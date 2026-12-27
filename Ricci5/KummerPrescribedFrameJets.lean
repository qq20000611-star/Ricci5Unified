import Ricci5.KummerPrescribedFrame

/-! A uniform expansion at prescribed labels.  After the explicit order
a⁴ term, every relative derivative is O(a⁸), with the same radius. -/
noncomputable section
open Matrix Filter Set Topology Metric
open scoped Matrix.Norms.Operator
namespace Ricci5.Kummer.PeriodChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
local notation "ω" => (⊤ : WithTop ℕ∞)

private theorem compact_coeff {U : Set (ℝ × Labels)} (hc : IsCompact U)
    {f : ℝ × Labels → Mat} (h : ∀ x ∈ U, ContDiffAt ℝ ω f x) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ U, ‖iteratedFDeriv ℝ n f x‖ ≤ K := by
  have ct : ContinuousOn (fun x => ‖iteratedFDeriv ℝ n f x‖) U := by
    intro x hx
    exact ((h x hx).differentiableAt_iteratedFDeriv (by simp)).continuousAt.norm.continuousWithinAt
  obtain ⟨L,l⟩ := hc.bddAbove_image ct
  exact ⟨max L 1,one_pos.trans_le (le_max_right _ _),fun x hx =>
    (l (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

private theorem translate_estimate {t s K : ℝ} {p u : Labels} {n : ℕ} {f : ℝ × Labels → Mat}
    {g : Labels → Mat} (hs : 0 ≤ s) (sm : ContDiffAt ℝ ω f (t,p+u))
    (b : ‖iteratedFDeriv ℝ n f (t,p+u)‖ ≤ K)
    (eq : g =ᶠ[𝓝 u] s • (fun v => f (t,p+v))) :
    ‖iteratedFDeriv ℝ n g u‖ ≤ K * s := by
  have sd : ContDiffAt ℝ n f (t,p+u) := sm.of_le le_top
  let F := fun q => f (t,q)
  have sl : ContDiffAt ℝ n F (p+u) := sd.comp (p+u) (contDiffAt_const.prodMk contDiffAt_id)
  have st : ContDiffAt ℝ n (fun v => F (p+v)) u :=
    sl.comp u (contDiffAt_const.add contDiffAt_id)
  rw [(eq.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_const_smul_apply st,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hs,iteratedFDeriv_comp_add_left,mul_comm]
  exact mul_le_mul_of_nonneg_right ((slice_bound sd).trans b) hs

theorem prescribed_frame_jets (C : ℝ) :
    ∃ (r : ℝ) (K : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < K n) ∧
    ∀ a : ℝ, a^4 ≤ r → ∀ p u : Labels, ‖p+u‖ ≤ C →
      let A := fun z => normalizer a (p + preimageShift a p z)
      A u * A u = 1 + a^4 • scatter (p+u) ∧
      ∀ n, ‖iteratedFDeriv ℝ n (fun v => A v - 1) u‖ ≤ K n * a^4 ∧
        ‖iteratedFDeriv ℝ n (fun v => A v - 1 - a^4 • leading (p+v)) u‖ ≤ K n * a^8 := by
  obtain ⟨r,rp,get⟩ := uniform_tube C (P:=fun x => ∀ᶠ z in 𝓝 x, Expansion z)
    (fun q => (expansion_at_zero q).eventually_nhds)
  let U := Icc (-r) r ×ˢ closedBall (0:Labels) C
  have hc : IsCompact U := isCompact_Icc.prod (isCompact_closedBall _ _)
  have xp (x : ℝ × Labels) (hx : x ∈ U) : Expansion x :=
    (get x.1 (abs_le.mpr hx.1) x.2 (mem_closedBall_zero_iff.mp hx.2)).self_of_nhds
  choose L lp l using compact_coeff hc (f:=firstCoeff) (fun x hx => (xp x hx).2.2.1)
  choose J jp j using compact_coeff hc (f:=secondCoeff) (fun x hx => (xp x hx).2.2.2.1)
  refine ⟨r,fun n => max (L n) (J n),rp,fun n => (lp n).trans_le (le_max_left _ _),?_⟩
  intro a ha p u hu A
  have at4 : |a^4| ≤ r := by rw [abs_of_nonneg (by positivity : 0 ≤ a^4)]; exact ha
  have mem : (a^4,p+u) ∈ U := ⟨abs_le.mp at4,mem_closedBall_zero_iff.mpr hu⟩
  have ev : ∀ᶠ v in 𝓝 u, Expansion (a^4,p+v) :=
    (continuousAt_const.prodMk_nhds (continuousAt_const.add continuousAt_id)).eventually
      (get _ at4 _ hu)
  have e (v) : A v = targetFrame (a^4,p+v) := target_identity _ _ _
  refine ⟨by rw [e]; exact (xp _ mem).2.1,?_⟩
  intro n
  constructor
  · refine translate_estimate (by positivity) (xp _ mem).2.2.1
      ((l n _ mem).trans (le_max_left _ _)) ?_
    filter_upwards [ev] with v hv
    rw [e]
    exact hv.2.2.2.2.1
  · refine translate_estimate (by positivity) (xp _ mem).2.2.2.1
      ((j n _ mem).trans (le_max_right _ _)) ?_
    filter_upwards [ev] with v hv
    rw [e,show a^8 = (a^4)^2 by ring]
    exact hv.2.2.2.2.2

end Ricci5.Kummer.PeriodChart
