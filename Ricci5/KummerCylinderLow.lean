import Ricci5.KummerCylinderBox

/-! # The lower orders follow from the top norm on a product cylinder -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {p : Ultrafilter I} {β : ℝ}

theorem time_drop (p : 0 ≤ M) (b : Bdd D F M) (c : Tick D F β M)
    (v : 0 < α) (l : α ≤ β) : Tick D F α (2*M) := by
  intro u x w y r h j a
  rcases le_total r 1 with z|z
  · exact (c x y h j a).trans (mul_le_mul (by linarith)
      (Real.rpow_le_rpow_of_exponent_ge h z l) (by positivity) (by positivity))
  apply (abs_sub _ _).trans
  have q := Real.one_le_rpow z v.le
  exact (add_le_add (b w y) (b u x)).trans (by nlinarith)

theorem low_control (p : 0 ≤ M) (a : ∀ y ∈ disk T z R, SpatialAt F y)
    (b : Bdd (disk T z R) F M) (c : ∀ i, Bdd (disk T z R) (ds i F) M)
    (j : Tick (disk T z R) F β M) (w : 1 ≤ β) : Osc (disk T z R) F 1 (7*M) := by
  intro u x v y r h n
  let l := (v.1,u.2)
  obtain ⟨t,k⟩ := disk_iff.mp y
  have e := (disk_iff.mp x).2
  have d : l ∈ disk T z R := disk_iff.mpr ⟨t,e⟩
  have i : Near u l r := ⟨by simpa [l] using h.le,n.time⟩
  have f := time_drop p b j one_pos w x d h i rfl
  refine (abs_sub_le _ (F l) _).trans ((add_le_add
    ((space_distance p a c t e k).trans (mul_le_mul_of_nonneg_left n.space (by positivity))) f).trans ?_)
  rw [Real.rpow_one]
  exact le_of_eq (by ring)

structure Bounds (T α : ℝ) (F : Field) (z : Y) (R M : ℝ) : Prop where
  nn : 0 ≤ M
  classical : ∀ y ∈ disk T z R, Smooth T F y
  estimate : Whole (disk T z R) (tower T F) 2 α M

namespace Bounds
variable (b : Bounds T α F z R M)
include b

theorem low : Bdd (disk T z R) F M := b.estimate.sup [] (by decide)
theorem grad (i) : Bdd (disk T z R) (ds i F) M := b.estimate.sup [some i] (by simp [cost])
theorem hess (i j) : Bdd (disk T z R) (ds i (ds j F)) M :=
  b.estimate.sup [some i,some j] (by simp [cost])
theorem tick : Tick (disk T z R) F 2 M :=
  time_distance b.nn b.classical (b.estimate.sup [none] (by decide))
theorem tick_grad (i) : Tick (disk T z R) (ds i F) (1+α) M :=
  b.estimate.time [some i] (by simp [cost])

theorem osc : Osc (disk T z R) F 1 (7*M) :=
  low_control b.nn (fun y m => (b.classical y m).space.differentiableAt (by simp))
    b.low b.grad b.tick one_le_two

theorem osc_grad (k : Fraction α) (i) : Osc (disk T z R) (ds i F) 1 (7*M) :=
  low_control b.nn (fun y m => dx_diff (b.classical y m).space i) (b.grad i)
    (fun j => b.hess j i) (b.tick_grad i) (le_add_of_nonneg_right k.pos.le)

end Bounds

end Ricci5.Cylinder
