import Ricci5.KummerA1GramDerivative

/-! # Four orthonormal parallel columns with a common anchor -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y}


def initial (Q : MF N) (j : N) : N → Scalar := fun i => Q i j ∘ center
def frameSolve (M Q : MF N) : MF N := fun i j => endpoint M (initial Q j) i

structure Transport (S T R a : ℝ) (M Q : MF N) : Prop extends SmallODE S T R M where
  matrix : RM (cyl S T R) a 2 M
  pulled : AxisM (cyl S T R) M
  reg : RM (cyl S T R) a 2 Q

theorem Transport.data (d : Transport S T R a M Q) (p : Fraction a) (j : N) :
    LinearData S T R a M (initial Q j) :=
  ⟨d.toSmallODE,d.matrix,d.pulled,fun i => (d.reg i j).centered p,fun _ => center_axial _ _,
    fun i => center_partial _ _ ((d.reg i j).centered p).smooth 0⟩

theorem Transport.regular (d : Transport S T R a M Q) (p : Fraction a) :
    RM (cyl S T R) a 2 (frameSolve M Q) := fun i j => (d.data p j).reg2 p i
theorem Transport.regX (d : Transport S T R a M Q) (p : Fraction a) :
    RM (cyl S T R) a 2 (MX 0 (frameSolve M Q)) := fun i j => (d.data p j).regX p i
theorem Transport.axial (d : Transport S T R a M Q) (p : Fraction a) :
    AxisM (cyl S T R) (frameSolve M Q) := fun i j => (d.data p j).axial i
theorem Transport.parallel (d : Transport S T R a M Q) (p : Fraction a) :
    Parallel (cyl S T R) M (frameSolve M Q) :=
  fun _ e => Matrix.ext fun i j => (d.data p j).deriv i e

theorem Transport.base (d : Transport S T R a M Q) (p : Fraction a) (e : z ∈ cyl S T R) :
    mat (frameSolve M Q) (center z) = mat Q (center z) :=
  Matrix.ext fun i j => (d.data p j).anchor i (center_in e) (pin_sp _ _)

theorem Transport.orth (d : Transport S T R a M Q) (p : Fraction a)
    (c : Compatible (cyl S T R) P M) (r : SM (cyl S T R) P)
    (u : AxisM (cyl S T R) P) (h : Ortho (cyl S T R) P Q) :
    Ortho (cyl S T R) P (frameSolve M Q) := by
  intro z e
  rw [c.pinned (d.parallel p) r (d.regular p).smooth u (d.axial p) e,d.base p e]
  exact h _ (center_in e)

end Ricci5.Kummer.AxisChart
