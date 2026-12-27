import Ricci5.EguchiHansonLocalInverse
import Ricci5.CapDyadicForcing

/-! Physical Gram matrices on rescaled axial boxes. The cap radius and
test radius may vary without any Hölder input on the outer cutoff. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}
open scoped ENNReal
open Ricci5.CapMoments Ricci5.PeriodMoments
open scoped Matrix.Norms.Operator
namespace ShellTests
variable {h1 : (0:ℝ)<1}

variable {P : Type*} [PseudoMetricSpace P] {S : Set P} {α L : ℝ}

structure AxialGram (h1 : (0:ℝ)<1) (S : Set P) (α L : ℝ) where
  localData : P → Data h1
  radius : P → ℝ
  cutoff : P → ℝ
  pos : ∀ x, 0<radius x
  inside : ∀ x∈S, 7*radius x≤cutoff x
  near : ∀ x∈S, (localData x).Near
  holder : ∀ x∈S, ∀ y∈S, Data.Close (localData x) (localData y) (L*dist x y^α)

namespace AxialGram

def A (g : AxialGram h1 S α L) (x : P) : PeriodMatrix :=
  (g.localData x).physical (g.pos x) (g.cutoff x)

theorem matrix (g : AxialGram h1 S α L) {x : P} (hx : x∈S) :
    g.A x=(g.localData x).gram := (g.localData x).physical_eq (g.pos x) (g.inside x hx)

theorem nonsingular (g : AxialGram h1 S α L) (x : P) (hx : x∈S) :
    (g.A x).det≠0 := by rw [g.matrix hx]; exact (g.near x hx).inverse.1

theorem inverse (g : AxialGram h1 S α L) (x : P) (hx : x∈S) :
    ‖(g.A x)⁻¹‖≤2/mass h1 := by rw [g.matrix hx]; exact (g.near x hx).inverse.2

theorem norm_diff (g : AxialGram h1 S α L) (x : P) (hx : x∈S) (y : P) (hy : y∈S) :
    ‖g.A x-g.A y‖≤(36*mass h1*L)*dist x y^α := by
  rw [g.matrix hx,g.matrix hy]
  exact (g.holder x hx y hy).gram_bound.trans_eq (by ring)

theorem inverse_diff (g : AxialGram h1 S α L) (x : P) (hx : x∈S) (y : P) (hy : y∈S) :
    ‖(g.A x)⁻¹-(g.A y)⁻¹‖≤(144/shellMass*L)*dist x y^α := by
  rw [g.matrix hx,g.matrix hy]
  exact ((g.holder x hx y hy).inverse_bound (g.near x hx) (g.near y hy)).trans_eq
    (by ring)

theorem solve (g : AxialGram h1 S α L) (hL : 0≤L) {B : ℝ}
    {f : P → Ricci5.PeriodMoments.Coeff} (h : BoxBound S α f B) :
    BoxBound S α (fun x => multipliers (g.A x) (f x))
      ((2/mass h1+(2/mass h1)^2*(36*mass h1*L))*B) := by
  have m := mass_pos h1
  exact h.solve (by positivity) (by positivity) g.nonsingular g.inverse g.norm_diff

end AxialGram

end ShellTests

end Ricci5.EguchiHanson.Link
