import Ricci5.KummerGlassLinear

/-! # Convexity of parabolic windows in the pointwise topology -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Glass

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Cylinder
variable {T α M N r s : ℝ} {z y : Y} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D D' : Set Y}
  {I : Type*} {p : Ultrafilter I} {f g : I → Field} {l : Filter I}

structure Window (T : ℝ) (D : Set Y) : Prop where
  pos : 0 < T
  sub : D ⊆ slab T
  near : ∀ z ∈ D, D ∈ 𝓝[slab T] z

structure Estimate (D : Set Y) (T α M : ℝ) (F : Field) : Prop where
  nn : 0 ≤ M
  smooth : ∀ z ∈ D, Smooth T F z
  bound : Whole D (tower T F) 2 α M

theorem blend {a b : ℝ} (i : 0 ≤ r) (j : 0 ≤ s) (l : r+s = 1)
    (h : |a| ≤ M) (k : |b| ≤ M) : |r*a+s*b| ≤ M := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg i,abs_of_nonneg j]
  exact (add_le_add (mul_le_mul_of_nonneg_left h i)
    (mul_le_mul_of_nonneg_left k j)).trans_eq (by rw [←add_mul,l,one_mul])

theorem convex (h : Window T D) : Convex ℝ {F | Estimate D T α M F} := by
  intro F a G b r s i j l
  change Estimate D T α M F at a
  change Estimate D T α M G at b
  have e (w : Word) (q : degree w ≤ 2) (z : Y) (m : z ∈ D) :=
    combine (a.smooth z m) (b.smooth z m) h.pos (h.sub m) q r s
  refine ⟨a.nn,fun z m => (scaled (a.smooth _ m) r).add (scaled (b.smooth _ m) s),?_,?_,?_⟩
  · intro w q z m
    rw [e w q z m]
    exact blend i j l (a.bound.sup w q _ m) (b.bound.sup w q _ m)
  · intro w q z m y n d p u
    rw [e w q.le y n,e w q.le z m,add_sub_add_comm,←mul_sub,←mul_sub]
    exact blend i j l (a.bound.top w q m n p u) (b.bound.top w q m n p u)
  intro w q z m y n d p u v
  rw [e w (by omega) y n,e w (by omega) z m,add_sub_add_comm,←mul_sub,←mul_sub]
  exact blend i j l (a.bound.time w q m n p u v) (b.bound.time w q m n p u v)

theorem Estimate.restrict (b : Estimate D T α M F) (h : D' ⊆ D) :
    Estimate D' T α M F :=
  ⟨b.nn,fun _ m => b.smooth _ (h m),b.bound.restrict h⟩

theorem Estimate.mono (b : Estimate D T α M F) (h : M ≤ N) :
    Estimate D T α N F :=
  ⟨b.nn.trans h,b.smooth,whole_mono b.bound h⟩

end Ricci5.Glass
