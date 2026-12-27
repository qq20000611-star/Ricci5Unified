import Ricci5.KummerWeightedInverse
import Ricci5.KummerOuterRigidity

/-! # Interior heat data at an arbitrary time on the rescaled cover -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Puncture

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder Outer
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

open AtlasHeat
variable {n m : ℕ} {c d a : ℝ}

variable {p : Ultrafilter I} {β : ℝ}

def tempo (F : Field) (z : Y) := deriv (fun t => F (t,z.2)) z.1

def deficit (F : Field) (z : Y) := tempo F z - ∑ i, ds i (ds i F) z

def slide (a : ℝ) (y : Y) : Y := (y.1+a,y.2)

@[simp] theorem back (a : ℝ) (y : Y) : slide a (slide (-a) y) = y := by
  simp [slide]

@[simp] theorem next (a : ℝ) (y : Y) : slide (-a) (slide a y) = y := by
  simp [slide]

@[simp] theorem slide_first (a : ℝ) (F : Field) (i : Ix) :
    ds i (F ∘ slide a) = ds i F ∘ slide a := rfl

@[simp] theorem slide_rate (a : ℝ) (F : Field) :
    tempo (F ∘ slide a) = tempo F ∘ slide a := by
  funext z
  exact deriv_comp_add_const (fun t => F (t,z.2)) a z.1

structure Regular (F : Field) (z : Y) : Prop where
  space : ContDiffAt ℝ 2 (slice F z.1) z.2
  time : DifferentiableAt ℝ (fun t => F (t,z.2)) z.1
  value : ContinuousAt F z
  rate : ContinuousAt (tempo F) z
  first : ∀ i, ContinuousAt (ds i F) z
  second : ∀ i j, ContinuousAt (ds i (ds j F)) z

theorem Regular.shift (b : Regular F (slide a z)) : Regular (F ∘ slide a) z := by
  have q : ContinuousAt (slide a) z := by unfold slide; fun_prop
  refine ⟨b.space,?_,b.value.comp q,by rw [slide_rate]; exact b.rate.comp q,
    fun i => (b.first i).comp q,fun i j => (b.second i j).comp q⟩
  exact DifferentiableAt.comp (g:=fun t => F (t,z.2)) (f:=fun t => t+a) z.1 b.time
    (differentiableAt_id.add_const a)

theorem Regular.undo (b : Regular (F ∘ slide a) z) : Regular F (slide a z) := by
  have q := Regular.shift (F:=F ∘ slide a) (a:=-a) (z:=slide a z) (by rwa [next])
  simpa [Function.comp_def] using q

end Ricci5.Puncture
