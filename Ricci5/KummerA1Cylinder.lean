import Ricci5.KummerA1Finite
import Ricci5.KummerA2Projection

/-! # Convex Euclidean cylinders and the axial projection -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

def cyl (S T R : ℝ) : Set Y := Ioo S T ×ˢ Metric.ball 0 R
instance cyl_open (S T R) : OpenD (cyl S T R) := ⟨isOpen_Ioo.prod Metric.isOpen_ball⟩

def axis (z : Y) : Y := (z.1,axisPt (z.2 0))
def rad (z : Y) := ‖normalPart z.2‖
def sp (i : Ix) (z : Y) := z.2 i
def time (z : Y) := z.1

variable {S T R S' R' : ℝ} {z y : Y}

theorem cyl_mem : z ∈ cyl S T R ↔ S < z.1 ∧ z.1 < T ∧ ‖z.2‖ < R := by
  simp only [cyl,Set.mem_prod,mem_Ioo,Metric.mem_ball,dist_zero_right,and_assoc]

theorem cyl_norm (j : z ∈ cyl S T R) : ‖z.2‖ < R := (cyl_mem.mp j).2.2
theorem cyl_in (j : z.1 ∈ Ioo S T) (h : ‖z.2‖ < R) : z ∈ cyl S T R :=
  cyl_mem.mpr ⟨j.1,j.2,h⟩
theorem smaller (j : S ≤ S') (h : R' ≤ R) : cyl S' T R' ⊆ cyl S T R :=
  fun _ v => cyl_in ⟨j.trans_lt v.1.1,v.1.2⟩ ((cyl_norm v).trans_le h)

theorem cyl_convex (S T R) : Convex ℝ (cyl S T R) :=
  (convex_Ioo _ _).prod (convex_ball _ _)
theorem sp_le (i : Ix) (z : Y) : |sp i z| ≤ ‖z.2‖ := coord_le _ _
theorem sp_lt (j : z ∈ cyl S T R) (i : Ix) : |sp i z| < R :=
  (sp_le i z).trans_lt (cyl_norm j)

theorem rad_nn (z) : 0 ≤ rad z := norm_nonneg _
theorem rad_le (z) : rad z ≤ ‖z.2‖ := normal_norm _
theorem rad_lt (j : z ∈ cyl S T R) : rad z < R := (rad_le _).trans_lt (cyl_norm j)
theorem normal_gap (z : Y) : ‖z.2-(axis z).2‖ = rad z := rfl

theorem axis_in (j : z ∈ cyl S T R) : axis z ∈ cyl S T R := by
  apply cyl_in (z:=axis z) j.1
  rw [axis,axis_norm]
  exact sp_lt j 0

theorem rad_shift (z y : Y) : rad y ≤ rad z + ‖y.2-z.2‖ := by
  have u := normal_dist y.2 z.2
  rw [dist_eq_norm] at u
  exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans u)

theorem sp_smooth (i : Ix) : ContDiff ℝ ∞ (sp i) :=
  (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp contDiff_snd
theorem axis_smooth : ContDiff ℝ ∞ axis :=
  contDiff_fst.prodMk ((sp_smooth 0).smul contDiff_const)

end Ricci5.Kummer.AxisChart
