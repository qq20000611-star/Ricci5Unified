import Ricci5.KummerA2Actions

/-! # Explicit inversion of the four normal coordinates and preservation of the axial coordinate -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def reflectSign (i : Ix) : ℝ := if i=0 then 1 else -1
def reflect (x : E) : E := WithLp.toLp 2 (fun i : Ix => reflectSign i * x i)

@[simp] theorem reflect_apply (x : E) (i : Ix) :
    reflect x i = reflectSign i * x i := rfl
@[simp] theorem reflectSign_sq (i : Ix) : reflectSign i * reflectSign i = 1 := by
  unfold reflectSign; split <;> norm_num
@[simp] theorem reflect_norm (x : E) : ‖reflect x‖ = ‖x‖ := by
  have u (i : Ix) : ‖reflectSign i‖ = 1 := by unfold reflectSign; split <;> simp
  simp only [PiLp.norm_eq_of_L2,reflect_apply,norm_mul,u,one_mul]

@[simp] theorem reflect_twice (x : E) : reflect (reflect x) = x := by
  ext i
  simp only [reflect_apply,←mul_assoc,reflectSign_sq,one_mul]

def reflection : E ≃ₗᵢ[ℝ] E where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_twice
  right_inv := reflect_twice
  map_add' := by intro x y; ext i; simp [mul_add]
  map_smul' := by intro c x; ext i; simp [mul_left_comm]
  norm_map' := reflect_norm

@[simp] theorem reflection_apply (x : E) : reflection x = reflect x := rfl

theorem reflect_basis (i : Ix) : reflect (e i) = reflectSign i • e i := by
  ext j
  by_cases h : j = i
  · subst j; simp
  simp [e,h]

def inversion : Motion := ⟨reflection,0,reflectSign,reflectSign_sq,reflect_basis⟩

def translate (v : E) : Motion :=
  ⟨LinearIsometryEquiv.refl ℝ E,v,fun _ => 1,fun _ => one_mul _,fun _ => (one_smul _ _).symm⟩

@[simp] theorem invert_apply (z : Y) : inversion.apply z = (z.1,reflect z.2) := by
  simp [Motion.apply,inversion]
@[simp] theorem translate_apply (v : E) (z : Y) : (translate v).apply z = (z.1,z.2+v) := rfl

@[simp] theorem translate_char (v : E) (w : Word) : (translate v).char w = 1 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [Motion.char, ih]
    cases i <;> simp [Motion.sign,translate]

end Ricci5.Kummer.AxisHeat
