import Ricci5.KummerB4Shear
import Ricci5.KummerB4Lower

/-! # Axial and fibre contractions in block diagonal coordinates -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]

def Frame.axial (a : Frame X ι) : Frame (Space X) (Option ι) where
  e := fun i => i.elim axis (fun j => up (a.e j))
  l := fun i => i.elim q (fun j => (a.l j).comp v)
  expand x := by
    rw [Fintype.sum_option]
    change q x • axis + ∑ i, a.l i (v x) • up (a.e i) = x
    rw [show ∑ i, a.l i (v x) • up (a.e i) = up (v x) by
      simp only [←map_smul,←map_sum,a.expand]]
    exact (decompose x).symm

def block (k : ℝ) (g : Form X) : Form (Space X) :=
  slot2 x y => k * q x * q y + g (v x) (v y)
theorem block_apply (k : ℝ) (g : Form X) (x y : Space X) :
    block k g x y = k * q x * q y + g (v x) (v y) := rfl

def sharpBlock (k : ℝ) (b : Sharp X) : Sharp (Space X) :=
  bundle (fun f => (k⁻¹ * f axis) • axis + up (b (f.comp up)))
    (by intro x y
        simp only [ContinuousLinearMap.add_comp,add_apply,map_add,mul_add,add_smul]
        abel)
    (by intro r x
        simp only [ContinuousLinearMap.smul_comp,smul_apply,map_smul,smul_eq_mul]
        module)

theorem sharpBlock_apply (k : ℝ) (b : Sharp X) (f : Dual (Space X)) :
    sharpBlock k b f = (k⁻¹ * f axis) • axis + up (b (f.comp up)) := rfl

@[simp] theorem sharpBlock_axis (k : ℝ) (b : Sharp X) :
    sharpBlock k b q = k⁻¹ • axis := by
  have e : q.comp (up (X:=X)) = 0 := by ext; rfl
  simp [sharpBlock_apply,e]

@[simp] theorem sharpBlock_up (k : ℝ) (b : Sharp X) (f : Dual X) :
    sharpBlock k b (f.comp v) = up (b f) := by
  have e : (f.comp v).comp up = f := by ext; rfl
  simp [sharpBlock_apply,e]

theorem Frame.trace_axial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Frame X ι) (k : ℝ) (b : Sharp X) (H : Bi (Space X) E) :
    a.axial.trace (sharpBlock k b) H =
      k⁻¹ • H axis axis + ∑ i, H (up (a.e i)) (up (b (a.l i))) := by
  simp [trace,axial,Fintype.sum_option]

omit [FiniteDimensional ℝ X] in
theorem Frame.tr_axial (a : Frame X ι) (H : Lin (Space X) (Space X)) :
    a.axial.tr H = q (H axis) + ∑ i, a.l i (v (H (up (a.e i)))) := by
  simp [tr,axial,Fintype.sum_option]

end Ricci5.Kummer.Residual
