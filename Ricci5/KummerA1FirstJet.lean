import Ricci5.KummerA1Hessian

/-! # Block form of an anchored or moving first jet on the axis -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


def jac (φ : Position) : MF Ix := fun i j => X j (part φ i)

def Equivariant (D : Set Y) (φ : Position) :=
  ∀ i, HasParity D (reflectSign i) (part φ i)

structure FirstJet (D : Set Y) (Z : Scalar) (A : MF N) (φ : Position) : Prop where
  value : ∀ z ∈ D, φ (axis z) = axisPt (Z z)
  zero : ∀ z ∈ D, ∀ j : N, jac φ 0 j.succ (axis z) = 0
  normal : ∀ z ∈ D, ∀ i j : N, jac φ i.succ j.succ (axis z) = A i j z

structure Adapted (D : Set Y) (a : ℝ) (G : MF Ix) (Z : Scalar) (A : MF N) (φ : Position) : Prop
    extends FirstJet D Z A φ where
  equivariant : Equivariant D φ
  regular : ∀ i, Reg D a 3 (part φ i)
  correction : Extra D a (part φ 0-Z)
  geodesic : ∀ z ∈ D, ∀ i j : N,
    X i.succ (X j.succ (part φ 0)) (axis z) = secondNormal G Z A i j z

theorem FirstJet.restrict (h : FirstJet D Z A φ) (v : D' ⊆ D) : FirstJet D' Z A φ :=
  ⟨fun _ e => h.value _ (v e),fun _ e => h.zero _ (v e),fun _ e => h.normal _ (v e)⟩

theorem Adapted.restrict (h : Adapted D a G Z A φ) (v : D' ⊆ D) : Adapted D' a G Z A φ :=
  ⟨h.toFirstJet.restrict v,fun i _ e => h.equivariant i _ (v e),
    fun i => (h.regular i).restrict v,
    ⟨h.correction.reg.restrict v,h.correction.dt.restrict v⟩,fun _ e => h.geodesic _ (v e)⟩

theorem Adapted.map (h : Adapted D a G Z A φ) : smoothMap D φ :=
  smoothMap_of_parts fun i => (h.regular i).smooth
theorem Adapted.jac_reg (h : Adapted D a G Z A φ) : RM D a 2 (jac φ) :=
  fun i j => (h.regular i).dx j

theorem Equivariant.point (u : Equivariant D φ) (e : z ∈ D) : φ (mirror z) = reflect (φ z) :=
  PiLp.ext fun i => u i _ e

theorem FirstJet.lift_eq (u : FirstJet D Z A φ) (e : z ∈ D) :
    lift φ (axis z) = lift (axMap Z) z := Prod.ext rfl (u.value _ e)

end Ricci5.Kummer.AxisChart
