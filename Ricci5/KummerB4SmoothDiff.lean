import Ricci5.KummerB4Segment

/-! # A uniform Lipschitz estimate in the scaled Hölder norm -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I : Type*} {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [FiniteDimensional ℝ E]
variable {d : Grid I} {w u : I → ℝ} {f g : Points I → E} {l : Points I → F}

open Segment

theorem H.smooth_diff {P : E → F} (hf : H d 1 f) (hg : H d 1 g)
    (e : H d w (fun x => f x - g x)) (a : ContDiff ℝ 2 P) :
    H d w (fun x => P (f x) - P (g x)) := by
  let R := hf.cost + hg.cost
  have Rp : 0 ≤ R := add_nonneg hf.pos.le hg.pos.le
  obtain ⟨K,hK,M,L⟩ := compact_bounds (a.fderiv_right (m:=1) (by norm_num)) R
  have kp := zero_lt_one.trans_le hK
  have C := one_le_mul_of_one_le_of_one_le hK e.one
  have D := a.differentiable (by norm_num)
  have bd (x : Points I) (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) :
      ‖mix (f x) (g x) t‖ ≤ R :=
    (mix_bound _ _ h).trans (add_le_add (hf.val_one x) (hg.val_one x))
  refine ⟨(K*e.cost)*(1+R),one_le_mul_of_one_le_of_one_le C (le_add_of_nonneg_right Rp),?_,?_⟩
  · intro x
    change ‖P (f x) - P (g x)‖ ≤ _
    rw [←sub_zero (P (f x) - P (g x)),←sub_self (P (g x))]
    apply four D
    intro t ht
    rw [sub_self,map_zero,sub_zero]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (M _ (bd x t ht)) (e.val x) (norm_nonneg _) kp.le)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right Rp)) (e.nonneg _)
  · intro i
    apply four D
    intro t ht
    let x := (i,true)
    let y := (i,false)
    let p := mix (f x) (g x) t
    let q := mix (f y) (g y) t
    let A := fderiv ℝ P p
    let B := fderiv ℝ P q
    have pq : ‖p-q‖ ≤ R * d.gap i := by
      rw [show R = hf.cost + hg.cost from rfl,add_mul]
      exact (mix_pair _ _ _ _ ht).trans (add_le_add (hf.diff_one i) (hg.diff_one i))
    have AB : ‖A-B‖ ≤ K * (R * d.gap i) :=
      (L p q (bd _ _ ht) (bd _ _ ht)).trans (mul_le_mul_of_nonneg_left pq kp.le)
    have z := (A.le_opNorm ((f x-g x)-(f y-g y))).trans
      (mul_le_mul (M p (bd x t ht)) (e.diff i) (norm_nonneg _) kp.le)
    have z' := ((A-B).le_opNorm (f y-g y)).trans
      (mul_le_mul AB (e.val y) (norm_nonneg _) (by have := d.nonneg i; positivity))
    change ‖A (f x-g x) - B (f y-g y)‖ ≤ _
    rw [show A (f x-g x) - B (f y-g y) =
      A ((f x-g x)-(f y-g y)) + (A-B) (f y-g y) by rw [sub_apply,map_sub A (f x-g x)]; abel]
    refine (norm_add_le _ _).trans ((add_le_add z z').trans ?_)
    change K * (e.cost * w i * d.gap i) + K * (R * d.gap i) * (e.cost * w i) ≤ _
    exact le_of_eq (by ring)

end Ricci5.Kummer.Residual
