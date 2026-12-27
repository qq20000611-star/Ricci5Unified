import Ricci5.KummerBoxAlgebra
import Mathlib.Analysis.Calculus.MeanValue

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A uniform second derivative estimate controls the Taylor remainder
in the scaled Hölder norm. The argument also applies at coincident
parameter values and coincident spatial points. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder.SecondOrder

theorem scalar_box_taylor {M b c : ℝ} {f g h : ℝ → ℝ}
    (hm : 0 ≤ M) (hb : b ∈ ball (1:ℝ) (1/2)) (hc : c ∈ ball (1:ℝ) (1/2))
    (df : ∀ t ∈ ball (1:ℝ) (1/2), HasDerivAt f (g t) t)
    (dg : ∀ t ∈ ball (1:ℝ) (1/2), HasDerivAt g (h t) t)
    (dh : ∀ t ∈ ball (1:ℝ) (1/2), |h t| ≤ M) :
    |f c - f b - (c-b)*g b| ≤ M * ‖c-b‖^2 := by
  let U := ball (1:ℝ) (1/2) ∩ closedBall b (dist c b)
  have cv : Convex ℝ U := (convex_ball _ _).inter (convex_closedBall _ _)
  have inb : b ∈ U := ⟨hb,mem_closedBall_self dist_nonneg⟩
  have inc : c ∈ U := ⟨hc,mem_closedBall.mpr le_rfl⟩
  have estimate (t : ℝ) (ht : t ∈ U) : ‖g t - g b‖ ≤ M * ‖c-b‖ := by
    have a := cv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=g) (f':=h) (C:=M) (fun z hz => (dg z hz.1).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_eq_abs]; exact dh z hz.1) inb ht
    exact a.trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm,← dist_eq_norm]; exact mem_closedBall.mp ht.2) hm)
  have diff (t : ℝ) (ht : t ∈ U) :
      HasDerivAt (fun z => f z - z * g b) (g t - g b) t := by
    simpa only [one_mul] using! (df t ht.1).sub ((hasDerivAt_id' t).mul_const (g b))
  have a := cv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun z => f z - z * g b) (f':=fun z => g z - g b)
    (fun z hz => (diff z hz).hasDerivWithinAt) estimate inb inc
  rw [sub_sub_sub_comm,← sub_mul,Real.norm_eq_abs,mul_assoc,← pow_two] at a
  exact a

theorem box_taylor {S : Set E} {s α M b c : ℝ} {f g h : ℝ → E → ℝ}
    (hs : 0 ≤ s) (hm : 0 ≤ M) (hb : b ∈ ball (1:ℝ) (1/2))
    (hc : c ∈ ball (1:ℝ) (1/2))
    (df : ∀ t ∈ ball (1:ℝ) (1/2), ∀ x ∈ S, HasDerivAt (fun a => f a x) (g t x) t)
    (dg : ∀ t ∈ ball (1:ℝ) (1/2), ∀ x ∈ S, HasDerivAt (fun a => g a x) (h t x) t)
    (dh : ∀ t ∈ ball (1:ℝ) (1/2), Box S s α (h t) M) :
    Box S s α (fun x => f c x - f b x - (c-b)*g b x) (M*‖c-b‖^2) := by
  refine ⟨by positivity,?_,?_⟩
  · intro x hx
    exact scalar_box_taylor (f:=fun a => f a x) (g:=fun a => g a x) (h:=fun a => h a x)
      hm hb hc (fun t ht => df t ht x hx) (fun t ht => dg t ht x hx)
      (fun t ht => (dh t ht).sup x hx)
  · intro x hx y hy
    have bound (t : ℝ) (ht : t ∈ ball (1:ℝ) (1/2)) :
        |s^α * (h t x - h t y)| ≤ M * ‖x-y‖^α := by
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hs α)]
      exact (dh t ht).osc x hx y hy
    have a := scalar_box_taylor (f:=fun t => s^α * (f t x - f t y))
      (g:=fun t => s^α * (g t x - g t y)) (h:=fun t => s^α * (h t x - h t y))
      (mul_nonneg hm (Real.rpow_nonneg (norm_nonneg _) α)) hb hc
      (fun t ht => ((df t ht x hx).sub (df t ht y hy)).const_mul _)
      (fun t ht => ((dg t ht x hx).sub (dg t ht y hy)).const_mul _) bound
    rw [← abs_of_nonneg (Real.rpow_nonneg hs α),← abs_mul]
    refine le_trans (le_of_eq (congrArg abs ?_)) (a.trans_eq (by ring))
    ring

end Ricci5.Kummer.Schauder.SecondOrder
