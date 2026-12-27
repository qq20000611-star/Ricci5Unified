import Ricci5.KummerA2Steps

/-! # A coordinate path with controlled excursion on the five-dimensional cover -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def coord (x : E) (i : Ix) : ℝ := x i
def move (d : E) (s : Finset Ix) : E := ∑ i ∈ s, coord d i • e i

theorem coord_le (x : E) (i : Ix) : |coord x i| ≤ ‖x‖ := by
  rw [←Real.norm_eq_abs]; exact PiLp.norm_apply_le x i

@[simp] theorem move_empty (d : E) : move d ∅ = 0 := by simp [move]
@[simp] theorem move_full (d : E) : move d Finset.univ = d := by
  ext j
  simp [move,e,coord,Pi.single_apply,mul_ite]

theorem move_insert {s : Finset Ix} {i : Ix} (h : i ∉ s) (d : E) :
    move d (insert i s) = coord d i • e i + move d s := Finset.sum_insert h

theorem move_norm (d : E) (s : Finset Ix) : ‖move d s‖ ≤ 5 * ‖d‖ := by
  apply (norm_sum_le _ _).trans
  have u : (s.card : ℝ) ≤ 5 := by
    exact_mod_cast (show s.card ≤ 5 from Finset.card_le_univ s)
  calc
    _ ≤ ∑ _ ∈ s, ‖d‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_smul,Real.norm_eq_abs,norm_e,mul_one]
      exact coord_le d i
    _ ≤ 5 * ‖d‖ := by simpa using mul_le_mul_of_nonneg_right u (norm_nonneg d)

theorem move_close {h : ℝ} {d : E} (e₁ : ‖d‖ ≤ h) (x : E)
    (s : Finset Ix) (i : Ix) {r : ℝ} (t : r ∈ uIcc 0 (coord d i)) :
    ‖x + move d s + r • e i - x‖ ≤ 6 * h := by
  have p := abs_le.mp ((coord_le d i).trans e₁)
  have v : |r| ≤ h := by
    rcases mem_uIcc.mp t with t | t <;> rw [abs_le] <;> constructor <;> linarith
  rw [add_assoc,add_sub_cancel_left]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_e,mul_one,Real.norm_eq_abs]
  linarith [move_norm d s]

theorem space_line (z : Y) (i : Ix) (s : ℝ) :
    line z (dir (some i)) s = (z.1,z.2+s • e i) := by cases z; simp [line,dir,Prod.mk_add_mk]
theorem time_line (z : Y) (s : ℝ) :
    line z (dir none) s = (z.1+s,z.2) := by cases z; simp [line,dir,Prod.mk_add_mk]

end Ricci5.Kummer.AxisHeat
