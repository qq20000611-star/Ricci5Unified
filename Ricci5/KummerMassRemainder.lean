import Ricci5.KummerMassUniform

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Rationalizing the change of volume separates one scalar remainder
per marked tip. The remaining factors have uniform derivatives even
when individual mass weights vanish. -/
noncomputable section
open Metric Set Filter Topology
namespace Ricci5.Kummer.RealGeometry

def massRemainder (x : MassData) (t : Tip) : ℝ :=
  x.1.1 * ((1 + massInput x t / Real.pi)^2 - 1) / (massRoot x + 1)

def invMassRemainder (x : MassData) (t : Tip) : ℝ :=
  -massRemainder x t / (x.1.1 * massFactor x)

theorem mass_remainder_smooth {x : MassData} (hc : 0 < x.1.1) (hw : x.1.2 ∈ massBody)
    (hv : massInput x ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) :
    ContDiffAt ℝ (⊤ : ℕ∞) massRemainder x ∧
    ContDiffAt ℝ (⊤ : ℕ∞) invMassRemainder x := by
  have c : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : MassData => z.1.1) x := contDiffAt_fst.fst
  have input : ContDiffAt ℝ (⊤ : ℕ∞) massInput x :=
    (c.inv hc.ne').smul contDiffAt_snd
  have factor := (mass_smooth hc hw hv).1
  have root : ContDiffAt ℝ (⊤ : ℕ∞) massRoot x := by
    apply (factor.div c hc.ne').congr_of_eventuallyEq
    filter_upwards [c.continuousAt.eventually_ne hc.ne'] with z hz
    exact (mul_div_cancel_right₀ (massRoot z) hz).symm
  have hr : 0 < massRoot x := Real.sqrt_pos.mpr (massRad_pos hw hv)
  have hf : 0 < massFactor x := mul_pos hr hc
  have rem : ContDiffAt ℝ (⊤ : ℕ∞) massRemainder x := by
    refine contDiffAt_pi.mpr fun t => ?_
    have ratio : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => 1 + massInput z t / Real.pi) x :=
      contDiffAt_const.add ((contDiffAt_pi.mp input t).div_const _)
    exact (c.mul ((ratio.pow 2).sub contDiffAt_const)).div
      (root.add contDiffAt_const) (add_pos hr one_pos).ne'
  exact ⟨rem,contDiffAt_pi.mpr fun t =>
    (contDiffAt_pi.mp rem t).neg.div (c.mul factor) (mul_pos hc hf).ne'⟩

theorem mass_remainder_bounds {c C : ℝ} (hc : 0 < c) :
    ∃ D H : ℕ → ℝ, (∀ n, 0 < D n ∧ 0 < H n) ∧
      ∀ z ∈ Icc c C, ∀ w ∈ massBody, ∀ u ∈ closedBall (0:Tip → ℝ) (c * (Real.pi/8)),
        MassJetBound (fun v => massRemainder ((z,w),v)) u D ∧
        MassJetBound (fun v => invMassRemainder ((z,w),v)) u H := by
  let K := Icc c C ×ˢ massBody
  let U := closedBall (0:Tip → ℝ) (c * (Real.pi/8))
  have hk : IsCompact K := isCompact_Icc.prod massBody_compact
  have hu : IsCompact U := isCompact_closedBall _ _
  have sm (x : MassData) (h : x ∈ K ×ˢ U) :
      ContDiffAt ℝ (⊤ : ℕ∞) massRemainder x ∧
      ContDiffAt ℝ (⊤ : ℕ∞) invMassRemainder x := by
    have pos : 0 < x.1.1 := hc.trans_le h.1.1.1
    apply mass_remainder_smooth pos h.1.2
    have bound : ‖x.2‖ ≤ c * (Real.pi/8) := mem_closedBall_zero_iff.mp h.2
    rw [mem_closedBall_zero_iff,massInput,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos]
    exact bound.trans (mul_le_mul_of_nonneg_right h.1.1.1 (by positivity))
  obtain ⟨D,hD,d⟩ := compact_slice_bounds (f:=massRemainder) hk hu (fun x h => (sm x h).1)
  obtain ⟨H,hH,j⟩ := compact_slice_bounds (f:=invMassRemainder) hk hu (fun x h => (sm x h).2)
  exact ⟨D,H,fun n => ⟨hD n,hH n⟩,fun z hz w hw u hit =>
    ⟨d (z,w) ⟨hz,hw⟩ u hit,j (z,w) ⟨hz,hw⟩ u hit⟩⟩

end Ricci5.Kummer.RealGeometry
