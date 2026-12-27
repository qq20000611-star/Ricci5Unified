import Ricci5.KummerOuterLattice

/-! # A bounded fundamental cell and a normal injectivity radius in the new lattice -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a : ℝ} {A : E ≃L[ℝ] E} {S : Set E} {L : E →L[ℝ] ℝ} {f g : E → ℝ}

def spanBound (A : E ≃L[ℝ] E) := max 1 (op (normedMap A).symm * 5)
def reach (A : E ≃L[ℝ] E) := (op (normedMap A))⁻¹/2

theorem cell_bounded (A : E ≃L[ℝ] E) (x : E) :
    ∃ v ∈ lattice A, ‖x-v‖ ≤ spanBound A := by
  let D := normedMap A
  refine ⟨D.symm (floors (D x)),?_,?_⟩
  · change D (D.symm (floors (D x))) ∈ unitPeriods
    rw [D.apply_symm_apply]
    exact floors_mem _
  have u := apply_le D.symm (D x - floors (D x))
  rw [map_sub,D.symm_apply_apply] at u
  exact u.trans ((mul_le_mul_of_nonneg_left (unit_domain _) (op_pos _).le).trans (le_max_right _ _))

theorem cell_separated (h : Aligned A) (v : E) (m : v ∈ lattice A) (k : normalPart v ≠ 0) :
    2 * reach A ≤ ‖normalPart v‖ := by
  have b : normalPart (normedMap A v) ≠ 0 := by
    rw [h.normed.normal]
    exact fun e => k ((normedMap A).injective (e.trans (map_zero _).symm))
  have d := unit_sep (normedMap A v) m b
  rw [h.normed.normal] at d
  have u := d.trans (apply_le _ _)
  rw [reach,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [← one_div]
  exact (div_le_iff₀ (op_pos _)).mpr (by rwa [mul_comm])

def cell (h : Aligned A) : Cover where
  Λ := lattice A
  marks := lattice A
  contains := le_rfl
  fixed := fun _ p => Or.inl p
  R := spanBound A
  size := le_max_left _ _
  bounded := cell_bounded A
  ι := reach A
  injective := half_pos (inv_pos.mpr (op_pos _))
  separated := cell_separated h

theorem cell_periods (h : Aligned A) : ((cell h).Λ : Set E) = periods A := lattice_eq A

end Ricci5.Outer
