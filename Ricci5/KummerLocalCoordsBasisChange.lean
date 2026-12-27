import Ricci5.KummerLocalCoordsWindow

/-! # Heat-coordinate frames under a general spatial linear change of basis -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.LocalCoords

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {b : Ix → Field} {r : ℝ} {φ : Ix → Field}

open Matrix

variable (L : BasisChange)

def rotated (L : BasisChange) (b : Ix → Field) (j : Ix) (y : Y) :=
  ∑ i, b i (change L.symm y) * L (e i) j

theorem rotated_drift (c : SpatialAt F (change L z)) (b : Ix → Field) :
    advect (rotated L b) F (change L z) = advect b (F ∘ change L) z := by
  simp only [advect,rotated,change_inv,ds_linear L c,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem rotate_data (a : DataAt T α q b (change L.symm y)) :
    DataAt T α (q.transform L) (rotated L b) y :=
  ⟨a.1.change L,fun _ => Local.total fun i =>
    ((a.2 i).comp (g:=L.symm) L.symm.contDiff.contDiffAt).mul (Local.const _)⟩

def basisM (L : BasisChange) : Mat := Matrix.of fun i j => L (e j) i

theorem basis_unit : IsUnit (basisM L) := by
  apply vecMul_injective_iff_isUnit.mp
  intro v w a
  by_contra b
  have r : (v-w) ᵥ* basisM L = 0 := by rw [sub_vecMul]; exact sub_eq_zero.mpr a
  apply adjoint_ne L (sub_ne_zero.mpr b)
  funext i
  rw [adjoint,grad_apply]
  exact congrFun r i

theorem rotate_basis (l : z ∈ slab T) (u : Around T α (q.transform L) (rotated L b) φ
    (change L z)) :
    Bochner.invertible (jacobian (fun i => φ i ∘ change L) z) := by
  have c i := (u.near.self_of_nhds i).1.value.near.self_of_nhdsWithin
    (show change L z ∈ slab T from l)
  have e : mat (jacobian (fun i => φ i ∘ change L) z) =
      mat (jacobian φ (change L z)) * basisM L := by
    ext i j
    exact ds_linear L (c i) j
  rw [Bochner.invertible,e]
  exact IsUnit.mul u.basis (basis_unit L)

end Ricci5.LocalCoords
