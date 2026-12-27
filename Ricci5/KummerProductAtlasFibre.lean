import Ricci5.KummerProductAtlasPlane
import Ricci5.KummerSpatialFrame

/-! # Real coordinates for the symmetric square -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer.AxisHeat Kummer.Residual Spatial
open HeatGauge (eu eu_axis)

abbrev J := {p : Ix × Ix // p.1 ≤ p.2}
abbrev Fibre := J → ℝ
def key (i j : Ix) : J := ⟨(min i j,max i j),min_le_max⟩

theorem key_comm (i j : Ix) : key i j = key j i := by
  simp [key,min_comm i j,max_comm i j]

@[simp] theorem key_of (c : J) : key c.val.1 c.val.2 = c := by
  exact Subtype.ext (Prod.ext (min_eq_left c.property) (max_eq_right c.property))

def sq (h : Fibre) : Mat 5 := Matrix.of fun i j => h (key i j)
def entries (A : Mat 5) : Fibre := fun c => A c.val.1 c.val.2

theorem sq_sym (h : Fibre) (i j : Ix) : sq h i j = sq h j i :=
  congrArg h (key_comm i j)

@[simp] theorem sq_pack {A : Mat 5} (h : ∀ i j, A i j = A j i) :
    sq (entries A) = A := by
  ext i j
  change A (min i j) (max i j) = _
  rcases le_total i j with hij|hji
  · rw [min_eq_left hij,max_eq_right hij]
  · rw [min_eq_right hji,max_eq_left hji,h]

@[simp] theorem pack_sq (h : Fibre) : entries (sq h) = h := by
  funext c
  exact congrArg h (key_of c)

def value (h : Fibre) (x y : E) := form (sq h) (eu.symm x) (eu.symm y)

theorem value_sum (h : Fibre) (x y : E) :
    value h x y = ∑ i, ∑ j, x i * (h (key i j) * y j) := by
  simp only [value,Spatial.apply,Matrix.mulVec,dotProduct,Finset.mul_sum]
  rfl

theorem value_sym (h : Fibre) (x y : E) : value h x y = value h y x := by
  rw [value_sum,value_sum,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [key_comm j i]; ring

@[simp] theorem value_e (h : Fibre) (i j : Ix) : value h (e i) (e j) = h (key i j) := by
  rw [value,←eu_axis,←eu_axis,eu.symm_apply_apply,eu.symm_apply_apply]
  exact entry (sq h) i j

end Ricci5.ProductAtlas
