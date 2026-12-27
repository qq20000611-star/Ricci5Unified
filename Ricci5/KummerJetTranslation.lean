import Ricci5.KummerClassicalJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On an interior ball, small translations of a continuously
differentiable coefficient are small in the Hölder norm. This bounds
the translated coefficients acting on the whole two-jet at once. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder.SecondOrder

theorem jet_translation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {o : E} {R s α : ℝ} {a : E → V} (ha : 0 < α) (hb : α < 1)
    (hs : 0 < s) (hR : s < R) (sm : ∀ x ∈ closedBall o R, ContDiffAt ℝ 1 a x)
    (ε : ℝ) (he : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ t ∈ ball (0:E) σ,
      (∀ x ∈ closedBall o s, ‖a x - a (x-t)‖ ≤ ε) ∧
      ∀ x ∈ closedBall o s, ∀ y ∈ closedBall o s,
        ‖(a x - a (x-t)) - (a y - a (y-t))‖ ≤ ε * dist x y ^ α := by
  let A := (2*s)^(1-α)
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  have K := isCompact_closedBall o R
  have c : ContinuousOn a (closedBall o R) :=
    fun x hx => (sm x hx).continuousAt.continuousWithinAt
  have dc : ContinuousOn (fderiv ℝ a) (closedBall o R) :=
    fun x hx => ((sm x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨d,hd,H⟩ := Metric.uniformContinuousOn_iff.mp
    (K.uniformContinuousOn_of_continuous c) ε he
  obtain ⟨k,hk,D⟩ := Metric.uniformContinuousOn_iff.mp
    (K.uniformContinuousOn_of_continuous dc) (ε/A) (div_pos he hA)
  refine ⟨min (R-s) (min d k),lt_min (sub_pos.mpr hR) (lt_min hd hk),?_⟩
  intro t ht
  obtain ⟨hr,ht'⟩ := lt_min_iff.mp (mem_ball.mp ht)
  obtain ⟨htd,htk⟩ := lt_min_iff.mp ht'
  have inc : closedBall o s ⊆ closedBall o R := closedBall_subset_closedBall hR.le
  have shift (x : E) : dist x (x-t) = dist t 0 := by simp [dist_eq_norm]
  have inside (x) (hx : x ∈ closedBall o s) : x-t ∈ closedBall o R := by
    apply mem_closedBall.mpr
    apply (dist_triangle (x-t) x o).trans
    rw [dist_comm (x-t),shift]
    linarith [mem_closedBall.mp hx]
  constructor
  · intro x hx
    rw [← dist_eq_norm]
    exact (H x (inc hx) _ (inside x hx) ((shift x).trans_lt htd)).le
  have der (x) (hx : x ∈ closedBall o s) :
      HasFDerivWithinAt (fun z => a z - a (z-t))
        (fderiv ℝ a x - fderiv ℝ a (x-t)) (closedBall o s) x := by
    have left := ((sm x (inc hx)).differentiableAt (by norm_num)).hasFDerivAt
    have right := ((sm (x-t) (inside x hx)).differentiableAt (by norm_num)).hasFDerivAt
    exact (left.sub ((hasFDerivAt_comp_sub t).mpr right)).hasFDerivWithinAt
  have bd (x) (hx : x ∈ closedBall o s) :
      ‖fderiv ℝ a x - fderiv ℝ a (x-t)‖ ≤ ε/A := by
    rw [← dist_eq_norm]
    exact (D x (inc hx) _ (inside x hx) ((shift x).trans_lt htk)).le
  intro x hx y hy
  have lip := (convex_closedBall o s).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f':=fun z => fderiv ℝ a z - fderiv ℝ a (z-t)) der bd hy hx
  have diam : dist x y ≤ 2*s := by
    linarith [dist_triangle_right x y o,mem_closedBall.mp hx,mem_closedBall.mp hy]
  have power : dist x y ^ (1-α) * dist x y ^ α = dist x y := by
    rw [← Real.rpow_add' dist_nonneg (add_pos (sub_pos.mpr hb) ha).ne',sub_add_cancel,Real.rpow_one]
  have small : ε/A * dist x y ^ (1-α) ≤ ε := by
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg diam (sub_nonneg.mpr hb.le))
      (div_nonneg he.le hA.le)).trans
    exact (div_mul_cancel₀ ε hA.ne').le
  rw [← dist_eq_norm x y] at lip
  apply lip.trans
  simpa only [mul_assoc,power] using mul_le_mul_of_nonneg_right small
    (Real.rpow_nonneg (dist_nonneg (x:=x) (y:=y)) α)

end Ricci5.Kummer.Schauder.SecondOrder
