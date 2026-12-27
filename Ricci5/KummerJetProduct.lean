import Ricci5.KummerClassicalJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A translated coefficient error is small in the same Hölder norm
after multiplication by a bounded Hölder jet. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {o : E} {R s α M J ε : ℝ} {g : E → Z}

theorem jet_product (hs : 0 < s) (hs' : s ≤ 1) (ha : 0 < α)
    (hm : 0 ≤ M) (he : 0 ≤ ε) {a : E → Z →L[ℝ] ℝ}
    (a0 : ∀ x ∈ closedBall o s, ‖a x‖ ≤ ε)
    (a1 : ∀ x ∈ closedBall o s, ∀ y ∈ closedBall o s,
      ‖a x - a y‖ ≤ ε * dist x y ^ α)
    (g0 : ∀ x ∈ closedBall o s, ‖g x‖ ≤ M)
    (g1 : ∀ x ∈ closedBall o s, ∀ y ∈ closedBall o s,
      ‖g x - g y‖ ≤ M * dist x y ^ α) :
    Box (closedBall o s) s α (fun x => a x (g x)) (2 * ε * M) := by
  refine ⟨by positivity,?_,?_⟩
  · intro x hx
    rw [← Real.norm_eq_abs]
    refine ((a x).le_of_opNorm_le (a0 x hx) _).trans ?_
    exact (mul_le_mul_of_nonneg_left (g0 x hx) he).trans (by nlinarith)
  intro x hx y hy
  have hp := Real.rpow_le_one hs.le hs' ha.le
  have aux := mul_le_mul_of_nonneg_right hp (abs_nonneg (a x (g x) - a y (g y)))
  rw [one_mul,← Real.norm_eq_abs] at aux
  rw [← Real.norm_eq_abs]
  apply aux.trans
  have e : a x (g x) - a y (g y) = a x (g x - g y) + (a x - a y) (g y) := by
    rw [map_sub,sub_apply]
    abel
  rw [e,← dist_eq_norm x y]
  have b1 := ((a x).le_of_opNorm_le (a0 x hx) (g x - g y)).trans
    (mul_le_mul_of_nonneg_left (g1 x hx y hy) he)
  have b2 := ((a x - a y).le_of_opNorm_le (a1 x hx y hy) (g y)).trans
    (mul_le_mul_of_nonneg_left (g0 y hy) (by positivity))
  exact ((norm_add_le _ _).trans (add_le_add b1 b2)).trans_eq (by ring)

theorem jet_shift_bound (hs : 0 < s) (hR : s ≤ R) (hr : R ≤ 1) (ha : 0 < α)
    (hm : 0 ≤ M) (he : 0 ≤ ε) {a : E → Z →L[ℝ] ℝ}
    (g0 : ∀ x ∈ closedBall o R, ‖g x‖ ≤ M)
    (g1 : ∀ x ∈ closedBall o R, ∀ y ∈ closedBall o R,
      ‖g x - g y‖ ≤ M * dist x y ^ α)
    (H : Box (closedBall o R) R α (fun x => a x (g x)) J)
    {t : E} (inc : ∀ x ∈ closedBall o s, x-t ∈ closedBall o R)
    (a0 : ∀ x ∈ closedBall o s, ‖a x - a (x-t)‖ ≤ ε)
    (a1 : ∀ x ∈ closedBall o s, ∀ y ∈ closedBall o s,
      ‖(a x - a (x-t)) - (a y - a (y-t))‖ ≤ ε * dist x y ^ α) :
    Box (closedBall o s) s α (fun x => a x (g (x-t))) (J + 2 * ε * M) := by
  have shift : Box (closedBall o s) s α (fun x => a (x-t) (g (x-t))) J := by
    refine ⟨H.nonneg,fun x hx => H.sup _ (inc x hx),?_⟩
    intro x hx y hy
    have b := (H.restrict (Subset.refl _) hs.le hR ha.le).osc _ (inc x hx) _ (inc y hy)
    rw [sub_sub_sub_cancel_right] at b
    exact b
  have err := jet_product (a:=fun x => a x - a (x-t)) (g:=fun x => g (x-t))
    hs (hR.trans hr) ha hm he a0 a1 (fun x hx => g0 _ (inc x hx))
    (fun x hx y hy => by simpa only [dist_sub_right] using g1 _ (inc x hx) _ (inc y hy))
  simpa only [sub_apply,add_sub_cancel, add_sub_cancel_right] using shift.add err hs.le

end Ricci5.Kummer.Schauder.SecondOrder
