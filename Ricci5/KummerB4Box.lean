import Ricci5.KummerB4Frozen
import Ricci5.KummerB4Cutoff
import Ricci5.KummerB4Collar
import Ricci5.KummerB4CorrectionPowers

/-! # Jets and errors evaluated on an arbitrary collection of scaled boxes -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

structure Box (I X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  z : Collar I X
  j : Points I → Jet X
  b : Points I → Sharp X
  v : Points I → ChangeField X
  w : Points I → ChangeField X
  κ : Points I → Cutoff (Space X)
  r₀ : Points I → Sharp (Space X)
  r : Points I → Sharp (Space X)
  rF : Points I → Sharp (Space X)

namespace Box
variable {o : Box I X} {p : I → Scale}
variable (o : Box I X)
def cut (i : Points I) := (o.κ i).apply (o.w i)
def χ (i : Points I) := (o.κ i).1
def frozen (i : Points I) := Base.frozen (o.j i) (o.b i) (o.z.family.k i)

variable (a : Frame X ι) (x y : Space X)

def lin (f : Points I → ChangeField X) (i : Points I) :=
  interior a (o.j i) (o.b i) (o.z.family.k i) (f i).1 (f i).2 x y

def val (i : Points I) :=
  Base.value a.axial x y (o.z.actual i) (o.z.rate i) (o.v i + o.cut i) (o.r i)

def old (i : Points I) :=
  Base.value a.axial x y (o.z.actual i) (o.z.rate i) (o.v i) (o.r₀ i)

def flat (i : Points I) :=
  Base.value a.axial x y (o.z.regular i) (o.z.regularRate i) (o.v i) (o.rF i)

def response (i : Points I) :=
  o.val a x y i - o.old a x y i - o.lin a x y o.cut i

def all (F : Points I → ℝ) (i : Points I) :=
  o.val a x y i - F i - o.χ i * o.lin a x y o.w i

def phase (Z : Points I → ℝ) (i : Points I) :=
  o.val a x y i - Z i - o.lin a x y o.cut i

def ref (i : Points I) := o.z.uncut a i x y

end Box

end Ricci5.Kummer.Residual
