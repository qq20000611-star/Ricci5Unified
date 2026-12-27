import Ricci5.KummerKatoAlgebra

/-! # Sharp derivative estimate from the first-order divergence constraint -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm EguchiHanson.Link
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

def isolate (X Y : Row) : Row := fun i k => 3*X i k - Y i k

theorem isolate_sq (X Y : Row) :
    dot (isolate X Y) (isolate X Y) = 9*dot X X - 6*dot Y X + dot Y Y := by
  simp only [dot,isolate,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem isolate_pair (X Y B : Row) :
    dot (isolate X Y) B = 3*dot X B - dot Y B := by
  simp only [dot,isolate,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

theorem row_square (X Y : Row) : dot X Y ^ 2 ≤ dot X X * dot Y Y := by
  simpa only [Fintype.sum_prod_type,sq,dot] using
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4 × Fin 3))
      (fun p => X p.1 p.2) (fun p => Y p.1 p.2))

theorem constrained (B : Row) (h : symbol B = 0) (u : Three) :
    3 * ∑ i, (u ⬝ᵥ B i)^2 ≤ 2 * (u ⬝ᵥ u) * dot B B := by
  let v : Space4 := fun i => u ⬝ᵥ B i
  let X := tangent u v
  have q : dot X B = v ⬝ᵥ v := by
    unfold dot
    conv_rhs => rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ∑ k, u k*v i*B i k = (u ⬝ᵥ B i)*v i
    simp only [dotProduct,Finset.sum_mul,mul_right_comm (u _)]
  have e : ∑ i, (u ⬝ᵥ B i)^2 = v ⬝ᵥ v := by simp only [sq,dotProduct,v]
  rw [e]
  have n : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have m : 0 ≤ dot B B := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have l : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rcases l.eq_or_lt with t|t
  · rw [← t,mul_zero]; exact mul_nonneg (by positivity) m
  have j := row_square (isolate X (dual (symbol X))) B
  rw [isolate_pair,q,dual_pair,h,dotProduct_zero,sub_zero,isolate_sq,dual_pair,dual_norm,
    show dot X X = _ from tangent_norm u v,show symbol X ⬝ᵥ symbol X = _ from symbol_norm u v] at j
  apply le_of_mul_le_mul_right _ t
  linarith only [j]

end Ricci5.Kato
