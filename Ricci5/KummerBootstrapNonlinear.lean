import Ricci5.KummerBootstrapLinear

/-! # Unbounded spatial regularity for rational quasilinear systems -/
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

variable {J : Type*} {q : Coeff J}

def every (P : Field → Prop) (F : Field) := ∀ n, level P n F

theorem every.first (a : every P F) : P F := a 0

theorem every.d (a : every P F) (i : Ix) : every P (ds i F) :=
  fun n => (step_iff.mp (a (n+1))).2 i

theorem every.down (a : every (high T α D) F) : every (low T α D) F :=
  fun n => (step_iff.mp (level_lower (a n))).1

/-- The coefficient and source formulae must preserve each class of rational
expressions with nonvanishing denominators on the chosen domain. -/
structure Quasi (T α : ℝ) (D : Set Y) (q : Coeff J) (u f : J → Field) : Prop where
  positive : ∀ z ∈ D, pos q z
  regular : ∀ c, high T α D (u c)
  equation : ∀ c, EqOn (q.principal T (u c)) (f c) D
  formula : ∀ {P}, Rule D P → (∀ c, P (u c)) → (∀ c i, P (ds i (u c))) →
    (∀ i j, P (q.A i j)) ∧ (∀ c, P (f c))

namespace Quasi
variable {u f : J → Field} (sys : Quasi T α D q u f) (o : Interior T α D)
include sys o

theorem spatial (c : J) : every (high T α D) (u c) := by
  intro m
  induction m generalizing c with
  | zero => exact sys.regular c
  | succ m h =>
    have r d := step_iff.mp (level_lower (h d))
    obtain ⟨a,b⟩ := sys.formula (o.levels m) (fun d => (r d).1) (fun d => (r d).2)
    exact o.linear sys.positive a (sys.regular c) (b c) (sys.equation c)

theorem closed (a : Rule D P) (h : ∀ c, every P (u c)) :
    (∀ i j, every P (q.A i j)) ∧ ∀ c, every P (f c) := by
  have r n := sys.formula (a.level o.openSet n) (fun c => h c n) (fun c i => (h c).d i n)
  exact ⟨fun i j n => (r n).1 i j,fun c n => (r n).2 c⟩

end Quasi

end Ricci5.Bootstrap
