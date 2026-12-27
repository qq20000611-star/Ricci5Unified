import Ricci5.KummerA2FixedAxes
import Mathlib.Algebra.Module.ZLattice.Basic

/-! # The spatial product of an arbitrary four-lattice and a circle -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

namespace ProductLattice

abbrev Fiber := Fin 4 → ℝ

def tail : E →+ Fiber where
  toFun x i := x i.succ
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem tail_apply (x : E) (i : Fin 4) : tail x i = x i.succ := rfl

def join (t : ℝ) (x : Fiber) : E := WithLp.toLp 2 (Fin.cons t x)

@[simp] theorem join_zero (t : ℝ) (x : Fiber) : join t x 0 = t := by simp [join]
@[simp] theorem tail_join (t : ℝ) (x : Fiber) : tail (join t x) = x := by
  ext i
  simp [join]
@[simp] theorem tail_reflect (v : E) : tail (reflect v) = -tail v := by
  ext i
  simp [reflectSign]

theorem tail_norm (v : E) : ‖tail v‖ ≤ ‖normalPart v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simpa [normal_apply] using PiLp.norm_apply_le (normalPart v) i.succ

theorem tail_ne {v : E} (e : normalPart v ≠ 0) : tail v ≠ 0 := by
  intro p
  apply e
  ext i
  cases i using Fin.cases with
  | zero => simp [normal_apply]
  | succ i => simpa [normal_apply] using congrFun p i

variable (L : Submodule ℤ Fiber) (c : ℝ)
def periods : AddSubgroup E where
  carrier := {v | (∃ k : ℤ, v 0 = k*c) ∧ tail v ∈ L}
  zero_mem' := ⟨⟨0,by simp⟩,by simp⟩
  add_mem' := by
    rintro x y ⟨⟨j,u⟩,m⟩ ⟨⟨k,v⟩,n⟩
    exact ⟨⟨j+k,by simp [u,v,add_mul]⟩,by rw [map_add]; exact L.add_mem m n⟩
  neg_mem' := by
    rintro x ⟨⟨j,u⟩,m⟩
    exact ⟨⟨-j,by simp [u]⟩,by rw [map_neg]; exact L.neg_mem m⟩

theorem vertical (x : E) : x - reflect x ∈ periods L c ↔ tail x + tail x ∈ L := by
  constructor
  · rintro ⟨_,h⟩
    simpa using h
  intro h
  exact ⟨⟨0,by simp [reflectSign]⟩,by simpa using h⟩

end ProductLattice

end Ricci5.Kummer.AxisHeat
