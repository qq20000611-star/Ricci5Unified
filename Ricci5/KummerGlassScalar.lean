import Ricci5.KummerGlassClosed
import Ricci5.KummerCylinderDiverge

/-! # Positive scalar multiples and compact control for a diverging tolerance -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Glass

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Cylinder
variable {T α M N r s : ℝ} {z y : Y} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D D' : Set Y}
  {I : Type*} {p : Ultrafilter I} {f g : I → Field} {l : Filter I}

theorem Estimate.scale (b : Estimate D T α M F) (t : 0 < T) (d : D ⊆ slab T) (p : 0 < r) :
    Estimate D T α (r*M) (r • F) := by
  have e (w : Word) (q : degree w ≤ 2) (z : Y) (m : z ∈ D) :=
    Glass.scale (b.smooth z m) t (d m) q r
  refine ⟨mul_nonneg p.le b.nn,fun z m => scaled (b.smooth z m) r,?_,?_,?_⟩
  · intro w q z m
    rw [e w q z m,abs_mul,abs_of_pos p]
    exact mul_le_mul_of_nonneg_left (b.bound.sup w q _ m) p.le
  · intro w q z m y n s u v
    rw [e w q.le y n,e w q.le z m,←mul_sub,abs_mul,abs_of_pos p,mul_assoc]
    exact mul_le_mul_of_nonneg_left (b.bound.top w q m n u v) p.le
  intro w q z m y n s u v j
  rw [e w (by omega) y n,e w (by omega) z m,←mul_sub,abs_mul,abs_of_pos p,mul_assoc]
  exact mul_le_mul_of_nonneg_left (b.bound.time w q m n u v j) p.le

theorem compact (k : Fraction α) (c : IsCompact D) (d : D ⊆ slab T) {b : I → ℝ}
    (a : ∀ y ∈ D, JetBound p T α f y) (h : Tendsto b p atTop) :
    ∀ᶠ i in p, Estimate D T α (b i) (f i) := by
  have t : ∀ᶠ i in p, ∀ y ∈ D, Smooth T (f i) y :=
    joint_compact c d (P:=fun i y => Smooth T (f i) y) fun y m => (a y m).smooth
  filter_upwards [t,compact_bound k c d (fun y m => (a y m).envelope) h,
    h.eventually (eventually_ge_atTop 0)] with i b e l using ⟨l,b,e⟩

end Ricci5.Glass
