import Ricci5.KummerBootstrapNonlinear
import Ricci5.KummerBootstrapJoint

/-! # Algebra of ordinary differentiability classes with spatial jets -/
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

def mixed (T α : ℝ) (D : Set Y) (n : ℕ) (F : Field) :=
  low T α D F ∧ ContDiffOn ℝ n F D

theorem Rule.every (a : Rule D P) (d : IsOpen D) : Rule D (Bootstrap.every P) := by
  refine ⟨fun c n => (a.level d n).const c,
    fun {_ _} f g n => (a.level d n).add (f n) (g n),
    fun {_ _} f g n => (a.level d n).mul (f n) (g n),
    fun {_} f g n => (a.level d n).inv (f n) g,
    fun {_ _} f g n => (a.level d n).congr (f n) g,
    fun {_} f => a.diff (f 0)⟩

theorem level_mono (a : ∀ {F}, P F → Q F) (h : level P n F) : level Q n F := by
  induction n generalizing F with
  | zero => exact a h
  | succ n ih => exact ⟨ih (step_iff.mp h).1, fun i => ih ((step_iff.mp h).2 i)⟩

namespace Interior
variable (o : Interior T α D)
include o

theorem mixes (n : ℕ) : Rule D (mixed T α D n) := by
  refine ⟨fun c => ⟨o.rule.const c,contDiffOn_const⟩,
    fun {_ _} f g => ⟨o.rule.add f.1 g.1,f.2.add g.2⟩,
    fun {_ _} f g => ⟨o.rule.mul f.1 g.1,f.2.mul g.2⟩,
    fun {_} f g => ⟨o.rule.inv f.1 g,f.2.inv g⟩,
    fun {_ _} f g => ⟨o.rule.congr f.1 g,f.2.congr g.symm⟩,
    fun {_} f => o.rule.diff f.1⟩

theorem init (f : every (low T α D) F) : every (mixed T α D 0) F := by
  intro m
  refine level_mono (P:=low T α D) ?_ (f m)
  intro G h
  refine ⟨h,?_⟩
  rw [Nat.cast_zero,contDiffOn_zero]
  exact fun z m => ((h z m).zero.cont o.frac).mono o.slabSet

theorem smooth_iff (a : high T α D F) :
    ContDiffOn ℝ (n+1 : ℕ) F D ↔ ContDiffOn ℝ n (df T F) D := by
  have h (z : Y) (m : z ∈ D) : HasFDerivAt F (df T F z) z :=
    (joint (o.slabSet m) o.frac (a z m)).hasFDerivAt (mem_of_superset (o.openSet.mem_nhds m)
      o.slabSet)
  have l : EqOn (fderiv ℝ F) (df T F) D := fun z m => (h z m).fderiv
  rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_fderiv_of_isOpen o.openSet]
  exact ⟨fun b => b.2.2.congr l.symm,fun b =>
    ⟨fun z m => (h z m).differentiableAt.differentiableWithinAt,by simp,b.congr l⟩⟩

end Interior

end Ricci5.Bootstrap
