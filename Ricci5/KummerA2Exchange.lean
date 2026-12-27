import Ricci5.KummerA2Translate

/-! # Passing derivatives through convolution when the source has that derivative -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {K F G : Field} {b : ℝ} {z : Y} {i : Dir}


def Along (i : Dir) (F G : Field) :=
  ∀ z : Y, HasDerivAt (fun s => F (line z (dir i) s)) (G z) 0

theorem line_line (z v : Y) (s t : ℝ) : line (line z v s) v t = line z v (s+t) := by
  simp [line,add_smul,add_assoc]

theorem Along.at_line (h : Along i F G) (z : Y) (s : ℝ) :
    HasDerivAt (fun t => F (line z (dir i) t)) (G (line z (dir i) s)) s := by
  have e := (h (line z (dir i) s)).scomp_of_eq s
    ((hasDerivAt_id' s).sub_const s) (by simp)
  simpa only [Function.comp_def,line_line,add_sub_cancel,one_smul] using! e

theorem source_diff (k : Kernel K) (f : Data F) (g : Data G)
    (h : Along i F G) (b : ℝ) : Along i (avg b K F) (avg b K G) := by
  intro z
  obtain ⟨M,m,e⟩ := g.bound
  let A := fun t y => K y * sample b F (line z (dir i) t) y
  let B := fun t y => K y * sample b G (line z (dir i) t) y
  have u (t) : Integrable (A t) := k.integrable f _ _
  have v (t) : Integrable (B t) := k.integrable g _ _
  have a (y) (t : ℝ) : HasDerivAt (fun t => A t y) (B t y) t := by
    have p (r : ℝ) : line z (dir i) r - δ b y = line (z - δ b y) (dir i) r := by
      unfold line; abel
    simp only [A,B,sample,p]
    exact (h.at_line _ t).const_mul _
  have d := (k.zero.integrable k.smooth.continuous.measurable).abs.mul_const M
  have r := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=A) (F':=B)
    univ_mem (Eventually.of_forall fun t => (u t).aestronglyMeasurable) (u 0)
    (v 0).aestronglyMeasurable (Eventually.of_forall fun y t _ => by
      simp only [B,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (e _) (abs_nonneg _)) d
    (Eventually.of_forall fun y t _ => a y t)
  simpa only [A,B,line_zero] using! r.2

theorem exchange (k : Kernel K) (f : Data F) (g : Data G) (h : Along i F G)
    (b₀ : 0 < b) (z : Y) :
    (b^cost i)⁻¹ * avg b (pd i K) F z = avg b K G z :=
  (avg_diff k f b₀ i z).unique (source_diff k f g h b z)

end Ricci5.Kummer.AxisHeat
