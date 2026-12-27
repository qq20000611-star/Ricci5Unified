import Ricci5.KummerBootstrapRule

/-! # An interior regularity scale for the spatial bootstrap -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bootstrap

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {P Q : Field → Prop} {n : ℕ} {i j : Ix}

structure Interior (T α : ℝ) (D : Set Y) : Prop where
  openSet : IsOpen D
  slabSet : D ⊆ slab T
  positive : 0 < T
  after : ∀ y ∈ D, 0 < y.1
  frac : Fraction α

def low (T α : ℝ) (D : Set Y) (F : Field) := ∀ y ∈ D, First T α F y
def high (T α : ℝ) (D : Set Y) (F : Field) := ∀ y ∈ D, Second T α F y

theorem step_iff :
    level P (n+1) F ↔ level P n F ∧ ∀ i, level P n (ds i F) := Iff.rfl

theorem level_base (a : level P n F) : P F := by
  induction n with
  | zero => exact a
  | succ n r => exact r (step_iff.mp a).1

theorem level_lower (a : level (high T α D) n F) :
    level (low T α D) (n+1) F := by
  induction n generalizing F with
  | zero =>
    exact ⟨fun y h => (a y h).value,fun i y h => (a y h).space i⟩
  | succ n r =>
    exact ⟨r (step_iff.mp a).1,fun i => r ((step_iff.mp a).2 i)⟩

namespace Interior
variable (o : Interior T α D)
include o

theorem localize {p : Y → Prop} (h : ∀ y ∈ D, p y) (x : z ∈ D) :
    ∀ᶠ y in 𝓝[slab T] z, p y :=
  mem_nhdsWithin_of_mem_nhds (mem_of_superset (o.openSet.mem_nhds x) (fun y a => h y a))

theorem rule : Rule D (low T α D) := by
  refine ⟨fun c y _ => First.const c,fun u v y x => (u y x).add (v y x),
    fun u v y x => (u y x).mul (v y x),fun u v y x => first_inv o.frac (u y x) (v y x),
    fun h e y x => (h y x).congr ?_,fun g y x => (g y x).near.self_of_nhdsWithin (o.slabSet x)⟩
  exact (e.eventuallyEq_of_mem (o.openSet.mem_nhds x)).filter_mono nhdsWithin_le_nhds

theorem levels (n : ℕ) : Rule D (level (low T α D) n) := o.rule.level o.openSet n

end Interior

end Ricci5.Bootstrap
