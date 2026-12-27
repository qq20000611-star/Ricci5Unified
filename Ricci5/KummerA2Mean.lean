import Ricci5.KummerA2Path

/-! # Mean value estimates from actual derivatives on the coordinate lines -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def Spatial (i : Ix) (F G : Field) (t : ℝ) :=
  ∀ x : E, HasDerivAt (fun s : ℝ => F (t, x+s • e i)) (G (t,x)) 0

variable {F G : Field} {t C h : ℝ} {x d : E} {i : Ix}

theorem Along.spatial (a : Along (some i) F G) (t : ℝ) : Spatial i F G t :=
  fun x => by simpa only [space_line] using! a (t,x)

theorem Spatial.slide (a : Spatial i F G t) (x : E) (r : ℝ) :
    HasDerivAt (fun s : ℝ => F (t,x+s • e i)) (G (t,x+r • e i)) r := by
  have h := (a (x+r • e i)).scomp_of_eq r ((hasDerivAt_id' r).sub_const r) (by simp)
  simpa only [Function.comp_def,add_assoc,←add_smul,add_sub_cancel,one_smul] using! h

theorem real_segment {f g : ℝ → ℝ} {u v : ℝ}
    (a : ∀ r, HasDerivAt f (g r) r) (b : ∀ r ∈ uIcc u v, |g r| ≤ C) :
    |f v - f u| ≤ C * |v-u| := by
  simp only [←Real.norm_eq_abs] at b ⊢
  exact (convex_uIcc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (a r).hasDerivWithinAt) b left_mem_uIcc right_mem_uIcc

theorem space_walk {D : Ix → Field} (a : ∀ i, Spatial i F (D i) t) (c : 0 ≤ C)
    (j : ‖d‖ ≤ h) (b : ∀ i y, ‖y-x‖ ≤ 6*h → |D i (t,y)| ≤ C) (s : Finset Ix) :
    |F (t,x+move d s) - F (t,x)| ≤ s.card * (C*h) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s v ih =>
    have u := real_segment ((a i).slide (x+move d s)) (u:=0) (v:=coord d i)
      (fun r p => b i _ (move_close j x s i p))
    simp only [zero_smul,add_zero,sub_zero] at u
    rw [move_insert v,add_comm (coord d i • e i),←add_assoc,Finset.card_insert_of_notMem v,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((s.card:ℝ) * _)]
    exact (abs_sub_le _ (F (t,x+move d s)) _).trans (add_le_add
      (u.trans (mul_le_mul_of_nonneg_left ((coord_le _ _).trans j) c)) ih)

theorem space_mean {D : Ix → Field} {y : E} (a : ∀ i, Spatial i F (D i) t) (c : 0 ≤ C)
    (j : ‖y-x‖ ≤ h) (b : ∀ i z, ‖z-x‖ ≤ 6*h → |D i (t,z)| ≤ C) :
    |F (t,y) - F (t,x)| ≤ 5 * (C*h) := by
  simpa only [move_full,add_sub_cancel,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
    using space_walk a c j b Finset.univ

end Ricci5.Kummer.AxisHeat
