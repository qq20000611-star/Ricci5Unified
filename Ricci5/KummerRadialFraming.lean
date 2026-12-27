import Ricci5.KummerPeriodFraming
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A smooth cutoff of the quaternion framing. Normalized straight segments
stay away from zero uniformly in the prescribed band. The radial map has an
explicit smooth inverse, fixes the inner ball and commutes with inversion. -/
noncomputable section
open Set
open scoped Quaternion
namespace Ricci5.Kummer.PeriodFrame

def segment (q : ℍ) (u : ℝ) := (1-u) • (1:ℍ)+u • q
def blend (q : ℍ) (u : ℝ) := (Real.sqrt (Quaternion.normSq (segment q u)))⁻¹ • segment q u

theorem segment_norm {q : ℍ} (hq : Quaternion.normSq q=1) (u : ℝ) :
    Quaternion.normSq (segment q u)=1-2*u*(1-u)*(1-q.re) := by
  rw [Quaternion.normSq_def'] at hq ⊢
  simp [segment]
  linear_combination u^2*hq

theorem segment_lower {q : ℍ} (hq : Quaternion.normSq q=1) (hr : -(1/2:ℝ)≤q.re)
    {u : ℝ} (hu : u∈Icc 0 1) : 1/4 ≤ Quaternion.normSq (segment q u) := by
  rw [segment_norm hq]
  have h := mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) (show 0≤q.re+1/2 by linarith)
  nlinarith [sq_nonneg (u-1/2)]

theorem blend_unit {q : ℍ} (hq : Quaternion.normSq q=1) (hr : -(1/2:ℝ)≤q.re)
    {u : ℝ} (hu : u∈Icc 0 1) : Quaternion.normSq (blend q u)=1 := by
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (segment_lower hq hr hu)
  rw [blend,Quaternion.normSq_smul,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

@[simp] theorem blend_zero (q : ℍ) : blend q 0 = 1 := by simp [blend,segment]

theorem blend_one {q : ℍ} (hq : Quaternion.normSq q=1) : blend q 1=q := by simp [blend,segment,hq]

/-- Smoothness at the centre follows from using squared Euclidean radius. -/
def transition (a : ℝ) (x : ℍ) := Real.smoothTransition (Quaternion.normSq x/a^2-1)

theorem transition_range (a : ℝ) (x : ℍ) : transition a x∈Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

def turn (a : ℝ) (q x : ℍ) := blend q (transition a x)*x

theorem turn_radius (a : ℝ) {q : ℍ} (hq : Quaternion.normSq q=1)
    (hr : -(1/2:ℝ)≤q.re) (x : ℍ) : Quaternion.normSq (turn a q x)=Quaternion.normSq x := by
  rw [turn,map_mul,blend_unit hq hr (transition_range a x),one_mul]

theorem turn_odd (a : ℝ) (q x : ℍ) : turn a q (-x) = -turn a q x := by simp [turn,transition,Quaternion.normSq_neg]

theorem turn_inner {a : ℝ} (ha : 0<a) (q x : ℍ) (hx : Quaternion.normSq x ≤ a^2) : turn a q x=x := by
  have h : transition a x=0 := Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_one (sq_pos_of_pos ha)).mpr hx))
  rw [turn,h,blend_zero,one_mul]

theorem turn_outer {a : ℝ} (ha : 0<a) {q : ℍ} (hq : Quaternion.normSq q=1)
    (x : ℍ) (hx : 2*a^2≤Quaternion.normSq x) : turn a q x=q*x := by
  have h : transition a x=1 := Real.smoothTransition.one_of_one_le (by
    have h₂ := (le_div_iff₀ (sq_pos_of_pos ha)).mpr hx
    linarith only [h₂])
  rw [turn,h,blend_one hq]

private theorem conjugate_blend (q : ℍ) (u : ℝ) : blend (star q) u=star (blend q u) := by
  have h : segment (star q) u = star (segment q u) := by simp [segment]
  simp only [blend,h,Quaternion.normSq_star,Quaternion.star_smul]

theorem undo_turn (a : ℝ) {q : ℍ} (hq : Quaternion.normSq q=1)
    (hr : -(1/2:ℝ)≤q.re) (x : ℍ) : turn a (star q) (turn a q x)=x := by
  have h : transition a (turn a q x)=transition a x := by rw [transition,turn_radius a hq hr]; rfl
  change blend (star q) (transition a (turn a q x))*turn a q x=x
  rw [h,conjugate_blend,turn,←mul_assoc,Quaternion.star_mul_self,
    blend_unit hq hr (transition_range a x)]
  simp

private theorem normSq_smooth : ContDiff ℝ (⊤ : ℕ∞) (Quaternion.normSq : ℍ → ℝ) := by
  have he (q : ℍ) : Quaternion.normSq q=‖q‖^2 := by rw [Quaternion.normSq_eq_norm_mul_self,sq]
  simp_rw [show (Quaternion.normSq : ℍ → ℝ) = (fun q : ℍ => ‖q‖^2) from funext he]
  exact contDiff_norm_sq ℝ

/-- Joint smoothness with the cap scale, the framing and the link point all varying. -/
theorem turn_smoothAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℝ} {q x : E → ℍ} {y : E}
    (ha : ContDiffAt ℝ (⊤ : ℕ∞) a y) (hp : 0<a y)
    (hq : ContDiffAt ℝ (⊤ : ℕ∞) q y) (hx : ContDiffAt ℝ (⊤ : ℕ∞) x y)
    (hunit : Quaternion.normSq (q y)=1) (hr : -(1/2:ℝ)≤(q y).re) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v => turn (a v) (q v) (x v)) y := by
  have ht : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => transition (a v) (x v)) y :=
    Real.smoothTransition.contDiff.contDiffAt.comp y
      (((normSq_smooth.contDiffAt.comp y hx).div (ha.pow 2) (pow_ne_zero 2 hp.ne')).sub contDiffAt_const)
  have hseg : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => segment (q v) (transition (a v) (x v))) y :=
    ((contDiffAt_const.sub ht).smul contDiffAt_const).add (ht.smul hq)
  have hs := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (segment_lower hunit hr (transition_range (a y) (x y)))
  exact ((((normSq_smooth.contDiffAt.comp y hseg).sqrt hs.ne').inv (Real.sqrt_pos.mpr hs).ne').smul hseg).mul hx

/-- The marked coordinate change on the double cover of the regular Kummer
link, together with its smooth inverse and its equivariance under ±1. -/
def turnEquiv {a : ℝ} (ha : 0<a) {q : ℍ} (hq : Quaternion.normSq q=1)
    (hr : -(1/2:ℝ)≤q.re) : ℍ ≃ₜ ℍ where
  toFun := turn a q
  invFun := turn a (star q)
  left_inv := undo_turn a hq hr
  right_inv x := by simpa using undo_turn a ((Quaternion.normSq_star q).trans hq) (by simpa using hr) x
  continuous_toFun := (contDiff_iff_contDiffAt.mpr
    (fun _ => turn_smoothAt contDiffAt_const ha contDiffAt_const contDiffAt_id hq hr)).continuous
  continuous_invFun := (contDiff_iff_contDiffAt.mpr
    (fun _ => turn_smoothAt contDiffAt_const ha contDiffAt_const contDiffAt_id
      ((Quaternion.normSq_star q).trans hq) (by simpa using hr))).continuous

end Ricci5.Kummer.PeriodFrame
