import Ricci5.KummerA2Actions
import Ricci5.KummerA2Graded

/-! # Propagation of symmetries through differentiation, summation and extension -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def Transforms (m : Motion) (s : ℝ) (F : Field) := ∀ z : Y, F (m.apply z) = s * F z
def JetRule (m : Motion) (s : ℝ) (V : Tower) :=
  ∀ w, Transforms m (s * m.char w) (V w)

variable {m : Motion} {s : ℝ} {F G : Field} {i : Dir} {u : Family}

theorem Transforms.extend (p : Transforms m s F) (T : ℝ) :
    Transforms m s (AxisHeat.extend T F) := by
  intro z
  by_cases e : z ∈ slab T
  · rw [ext_eq _ ((m.slab_eq T z).mpr e),ext_eq _ e,p z]
  rw [ext_out _ (mt (m.slab_eq T z).mp e),ext_out _ e,mul_zero]

theorem Transforms.derivative (p : Transforms m s F) (d : Along i F G) :
    Transforms m (s * m.sign i) G := by
  intro z
  have a := (d (m.apply z)).scomp_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).const_mul (m.sign i)) (by simp)
  have e := (d z).const_mul s
  simp only [Function.comp_def,←m.line_map,p _,mul_one,smul_eq_mul] at a
  have h := congrArg (fun x => m.sign i * x) (a.unique e)
  simp only [←mul_assoc,m.sign_sq,one_mul] at h
  rw [h,mul_comm (m.sign i) s]

theorem Coherent.rule (d : Coherent u) {b : ℝ} (g : 0 < b)
    (h : Transforms m s (u b [])) : JetRule m s (u b) := by
  intro w
  induction w with
  | nil => simpa only [Motion.char,mul_one] using h
  | cons i w ih =>
    rw [Motion.char,mul_comm (m.sign i),←mul_assoc]
    exact ih.derivative (d _ g w i)

theorem sum_rule {B : ℝ} (d : 0 < B) (h : ∀ b, 0 < b → JetRule m s (u b)) :
    JetRule m s (total B u) := by
  intro w z
  simp only [total,h _ (scale_pos d _) w z,tsum_mul_left]

end Ricci5.Kummer.AxisHeat
