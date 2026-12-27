import Ricci5.KummerA2Steps
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Spatial signed isometries and translations on the flat cover -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

structure Motion where
  A : E ≃ₗᵢ[ℝ] E
  v : E
  σ : Ix → ℝ
  unit : ∀ i, σ i * σ i = 1
  basis : ∀ i, A (e i) = σ i • e i

namespace Motion
variable (m : Motion)

def linear (z : Y) : Y := (z.1,m.A z.2)
def apply (z : Y) : Y := (z.1,m.A z.2 + m.v)
def sign : Dir → ℝ
  | none => 1
  | some i => m.σ i

def char : Word → ℝ
  | [] => 1
  | i::w => m.sign i * char w

@[simp] theorem sign_sq (i : Dir) : m.sign i * m.sign i = 1 := by
  cases i with
  | none => simp [sign]
  | some i => exact m.unit i

theorem line_map (z : Y) (i : Dir) (t : ℝ) :
    m.apply (line z (dir i) t) = line (m.apply z) (dir i) (m.sign i * t) := by
  cases i with
  | none => cases z; simp [line,apply,dir,sign,Prod.mk_add_mk]
  | some i =>
    cases z
    simp only [line,dir,Prod.mk_add_mk,Prod.smul_mk,apply,sign,map_add,map_smul,m.basis,
      smul_smul,smul_zero,add_zero]
    rw [mul_comm,add_right_comm]

theorem commute (z y : Y) (b : ℝ) :
    m.apply z - δ b (m.linear y) = m.apply (z-δ b y) := by
  simp only [apply,linear,δ,Prod.mk_sub_mk,Prod.fst_sub,Prod.snd_sub,map_sub,map_smul]
  rw [add_sub_right_comm]

theorem change (f : Field) : (∫ y, f (m.linear y)) = ∫ y, f y := by
  have p : MeasurePreserving m.linear (volume : Measure Y) volume :=
    (LinearIsometryEquiv.refl ℝ ℝ).measurePreserving.prod m.A.measurePreserving
  exact p.integral_comp ((Homeomorph.refl ℝ).prodCongr m.A.toHomeomorph).measurableEmbedding f

theorem slab_eq (T : ℝ) (z : Y) : m.apply z ∈ slab T ↔ z ∈ slab T := Iff.rfl
end Motion

end Ricci5.Kummer.AxisHeat
