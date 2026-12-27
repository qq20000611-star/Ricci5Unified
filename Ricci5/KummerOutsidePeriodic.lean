import Ricci5.KummerOutsideOrient
import Ricci5.KummerOutsideShift

/-! # Periodicity and the two symmetries for tensor-valued exterior data -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

variable {R D : J → Field} {j : J} {z : Y}

structure Periodic (R : J → Field) : Prop where
  translate : ∀ j t x y, x-y ∈ Outer.periods Outer.angles → R j (t,x) = R j (t,y)
  flip : ∀ j, Outer.Symmetric (parity j) (R j)

namespace Periodic
variable (q : Periodic R)
include q

theorem reflected (j : J) (t : ℝ) (x : E) : R j (t,reflect x) = parity j * R j (t,x) := by
  simpa only [invert_apply] using (q.flip j).1 (t,x)

theorem shifted (g : G) (l : foot y = halfPeriod g.toAdd.1 + foot x)
    (a : y 0 = angle g (x 0)) (t : ℝ) :
    sign g (live R (t,y)) = live R (t,x) := by
  funext j
  rw [sign_apply,factor_eq]
  change _ * R j (t,y) = R j (t,x)
  by_cases h : g.toAdd.2 = 0
  · have b : y 0 = x 0 := by simpa [angle,h] using a
    rw [ite_eq_left h,one_mul]
    exact q.translate _ _ _ _ (translated (by rw [b]) l)
  have b : y 0 = -(x 0) := by simpa [angle,h] using a
  have z : y - (-reflect x) ∈ Outer.periods Outer.angles :=
    translated (b:=g.toAdd.1) (by simp [b,reflectSign]) (by rw [foot_neg,foot_reflect,neg_neg,l])
  rw [ite_eq_right h,q.translate _ _ _ _ z,(q.flip j).2 (t,reflect x),q.reflected]
  change parity j * (parity j * _) = _
  rw [← mul_assoc,show parity j * parity j = 1 from Weighted.parity_sq _,one_mul]

theorem consistency (m : 0 < ρ x) (n : 0 < ρ y) (e : project x = project y) (t : ℝ) :
    frame x ((frame y).symm (live R (t,y))) = live R (t,x) := by
  have k : Circle.exp (x 0) = Circle.exp (y 0) := congrArg Prod.snd e
  have b : quotientPoint (foot x) = quotientPoint (foot y) := congrArg (blowdown ∘ Prod.fst) e
  rcases (Quotient.exact b : signSetoid.r (foot x) (foot y)) with d|d
  · rw [frame_pos m n d k,LinearEquiv.apply_symm_apply]
    funext j
    exact (q.translate _ _ _ _ (same k d)).symm
  have u : foot x = foot (reflect y) := by rw [foot_reflect,d]
  have v : Circle.exp (x 0) = Circle.exp (reflect y 0) := by simp [k,reflectSign]
  rw [frame_pos m (reflect_positive n) u v]
  funext j
  rw [frame_flip n,LinearEquiv.apply_symm_apply]
  exact (q.reflected j t y).symm.trans (q.translate _ _ _ _ (same v u)).symm

end Periodic

end Ricci5.Outside
