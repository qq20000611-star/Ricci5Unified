import Ricci5.KummerALEEndMetric

/-! # Uniform bounds for every mixed derivative of both annular defects -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate Quaternion
variable {p y j : C2} {c e : ℂ} {side : Bool}

open Kummer.Forms
variable {ε : ℝ}

abbrev EndPoint := ℝ × C2 × C2 × Spin
def endData (z : EndPoint) :=
  (endMetric z.1 z.2.1 z.2.2.1, endVector z.1 z.2.2.2 z.2.1)

theorem planar_smooth : ContDiff ℝ ∞ planarPart := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [planarPart] <;> fun_prop

theorem orbit_smooth : ContDiff ℝ ∞ (fun y : Spin × C2 => orbit (planarPart y.1) y.2) := by
  have e : (fun y : Spin × C2 => orbit (planarPart y.1) y.2) =
      fun y => quat.symm ((1/2:ℝ) • (body (planarPart y.1) * quat y.2)) := by
    funext y
    exact quat.eq_symm_apply.mpr (orbit_quaternion _ _)
  rw [e]
  have := planar_smooth
  fun_prop

variable [FlatShape]

theorem end_smooth {z : EndPoint} (ht : 0 ≤ z.1) (h : 0 < flatNorm z.2.1) :
    ContDiffAt ℝ ∞ endData z := by
  let W : EndPoint → ℝ := fun y => flatNorm y.2.1
  have cw : ContDiff ℝ ∞ W := by unfold W flatNorm; fun_prop
  have sq : ContDiffAt ℝ ∞ (fun y => root y.1 (W y)) z :=
    ((cw.contDiffAt.pow 2).add contDiffAt_fst).sqrt
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos h) ht).ne'
  have k := root_pos ht h
  have d : ContDiffAt ℝ ∞ (fun y => deficit y.1 (W y)) z :=
    contDiffAt_const.div (sq.mul (sq.add cw.contDiffAt)) (mul_pos k (add_pos k h)).ne'
  have f : ContDiffAt ℝ ∞ (fun y => surplus y.1 (W y)) z :=
    contDiffAt_const.div (cw.contDiffAt.mul (sq.add cw.contDiffAt)) (mul_pos h (add_pos k h)).ne'
  have c : ContDiff ℝ ∞ (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  apply ContDiffAt.prodMk
  · exact ((f.mul (show ContDiffAt ℝ ∞
        (fun y : EndPoint => Complex.normSq (CanonicalForm.area y.2.1 y.2.2.1)) z by
          unfold CanonicalForm.area; fun_prop)).sub
      (d.mul (show ContDiffAt ℝ ∞ (fun y : EndPoint =>
        Complex.normSq (radialLinear y.2.1 y.2.2.1)) z by unfold radialLinear; fun_prop))).div
          cw.contDiffAt h.ne'
  · exact d.smul (orbit_smooth.contDiffAt.comp z
      (show ContDiffAt ℝ ∞ (fun y : EndPoint => (y.2.2.2,y.2.1)) z by fun_prop))

def endWindow : Set EndPoint :=
  Icc (0:ℝ) 1 ×ˢ Annular.centers ×ˢ Metric.closedBall (0:C2) 1 ×ˢ Metric.closedBall (0:Spin) 1

theorem end_compact : IsCompact endWindow :=
  isCompact_Icc.prod (Annular.centers_compact.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))

theorem end_bounds (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ endWindow, ‖iteratedFDeriv ℝ n endData z‖ ≤ C := by
  have h : ContinuousOn (fun z => ‖iteratedFDeriv ℝ n endData z‖) endWindow := by
    intro z k
    have i : 0 < flatNorm z.2.1 := (by norm_num : (0:ℝ) < 1/2).trans_le k.2.1.1
    exact ((end_smooth (z:=z) k.1.1 i).differentiableAt_iteratedFDeriv
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))).continuousAt.norm.continuousWithinAt
  obtain ⟨C,H⟩ := end_compact.bddAbove_image h
  exact ⟨max 0 C,le_max_left _ _,fun _ k => (H (mem_image_of_mem _ k)).trans (le_max_right _ _)⟩

end Ricci5.ALE
