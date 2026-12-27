import Ricci5.KummerA3Equation
import Ricci5.KummerA3Trace

/-! # Exact moving tests, including the cutoff commutator -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap

open scoped RealInnerProductSpace
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Material representation on the test support. One can use L² of a
fixed reference measure for H, with the varying density absorbed in q.
The only integration by parts input is the transverse formal adjoint. -/
structure Material (p : Problem X Y Z) (ι H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  s : Slab
  row : ι → ℝ → ℝ → Z →ₗ[ℝ] ℝ
  separates : ∀ v, (∀ i, ∀ t ∈ Ioo s.lo s.hi, ∀ z, row i t z v = 0) → v = 0
  q : ι → Field H
  qt : ι → Field H
  qz : ι → Field H
  qzz : ι → Field H
  adj : ι → Field H
  u : X → Field H
  dt : X → Field H
  dz : X → Field H
  dzz : X → Field H
  L : X → Field H
  data : Y → Field H
  tests : ∀ i, Motion s (q i) (qt i) (qz i) (qzz i)
  fields : ∀ w, Motion s (u w) (dt w) (dz w) (dzz w)
  initial : ∀ w z, u w s.lo z = 0
  op : ∀ w, ∀ t ∈ Ioo s.lo s.hi, ∀ z,
    data (p.P w) t z = dt w t z - s.c t • dzz w t z - L w t z
  adjoint : ∀ i w, ∀ t ∈ Ioo s.lo s.hi, ∀ z,
    ⟪q i t z, L w t z⟫ = ⟪adj i t z,u w t z⟫
  source : ∀ i f, ∀ t ∈ Ioo s.lo s.hi, ∀ z, row i t z (p.C f) = ⟪q i t z,data f t z⟫
  lower : ∀ i w, ∀ t ∈ Ioo s.lo s.hi, ∀ z, row i t z (p.N w) =
    ⟪adj i t z,u w t z⟫ + ⟪qt i t z - s.c t • qzz i t z,u w t z⟫ -
    2*s.c t*⟪qz i t z,dz w t z⟫

namespace Material
variable {p : Problem X Y Z} (a : Material p ι H)
def constraint (w : X) := ∀ i, Vanishes a.s (pair (a.q i) (a.u w))
def solves (f : Y) (w : X) (v : Z) := p.P w = f + p.M v ∧ a.constraint w

theorem differentiated (i : ι) (w : X) (t : ℝ) (ht : t ∈ Ioo a.s.lo a.s.hi) (z : ℝ) :
    a.row i t z (p.C (p.P w) + p.N w) =
      (pair (a.q i) (a.dt w) + pair (a.qt i) (a.u w)) t z -
      a.s.c t * (pair (a.q i) (a.dzz w) + pair (a.qz i) (a.dz w) +
        (pair (a.qz i) (a.dz w) + pair (a.qzz i) (a.u w))) t z := by
  rw [map_add,a.source _ _ _ ht,a.op _ _ ht,a.lower _ _ _ ht]
  simp only [inner_sub_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
    a.adjoint i w t ht, Pi.add_apply,pair]
  ring

theorem projected (w : X) : a.constraint w ↔ p.Projected w := by
  have e (i) := ((a.tests i).pairing (a.fields w) (a.initial w)).iff_zero
  constructor
  · intro h
    apply a.separates
    intro i t ht z
    rw [a.differentiated _ _ _ ht]
    exact (e i).mp (h i) t ht z
  intro h i
  apply (e i).mpr
  intro t ht z
  rw [← a.differentiated i w t ht,h,map_zero]

theorem equivalence (f : Y) (w : X) (v : Z) :
    a.solves f w v ↔ p.Solution f w v := and_congr_right' (a.projected w)

theorem formula {f : Y} {w : X} {v : Z} (h : a.solves f w v) :
    v = -p.G.symm (p.C f + p.N w) :=
  (p.multiplier h.1).mp ((a.projected w).mp h.2)

end Material
end Ricci5.Kummer.MovingCap
