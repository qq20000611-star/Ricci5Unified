import Ricci5.KummerA1ZoomNorm

/-! # Component amplitudes and derivatives in the rescaled coordinates -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}



theorem Smooth.whole_mul [OpenD D] (f : Smooth D F) (b : D' ⊆ D)
    (m : Whole D' (jet F) k a c) (l : 0 ≤ r) :
    Whole D' (jet (fun y => r*F y)) k a (r*c) := by
  constructor
  · intro w e y v
    rw [f.jet_mul w r (b v),abs_mul,abs_of_nonneg l]
    exact mul_le_mul_of_nonneg_left (m.sup w e _ v) l
  · intro w e x u y v h d j
    rw [f.jet_mul w r (b v),f.jet_mul w r (b u),←mul_sub,abs_mul,abs_of_nonneg l,mul_assoc]
    exact mul_le_mul_of_nonneg_left (m.top w e u v d j) l
  intro w e x u y v h d j t
  rw [f.jet_mul w r (b v),f.jet_mul w r (b u),←mul_sub,abs_mul,abs_of_nonneg l,mul_assoc]
  exact mul_le_mul_of_nonneg_left (m.time w e u v d j t) l

theorem NormOnBoxes.amplitude [OpenD D] {A : Y → Scalar} (m : NormOnBoxes D a k q A)
    (f : ∀ z, Smooth D (A z)) :
    NormOnBoxes D a k (q+1) (fun z y => rad z * A z y) := by
  obtain ⟨C,c,v⟩ := m
  refine ⟨C,c,fun z g => ?_⟩
  let _ : OpenD ((zoom z) ⁻¹' D) := ⟨(domain_open D).preimage (zoom_smooth z).continuous⟩
  have b : modelBox ⊆ (zoom z) ⁻¹' D := fun _ l => g.inside (zoom_mem z l)
  rw [Real.rpow_add g.pos,Real.rpow_one,←mul_assoc,mul_comm _ (rad z)]
  exact ((f z).zoomed z).whole_mul b (v z g) g.pos.le

def Differentiated (D : Set Y) (a : ℝ) (k : ℕ) (q : ℝ) (A : Y → Scalar) :=
  ∀ i, ∃ C, 0 < C ∧ ∀ z, Good D z →
    Whole modelBox (jet (X i (A z ∘ zoom z))) k a (C*rad z^q)

theorem NormOnBoxes.derivative {A : Y → Scalar} (m : NormOnBoxes D a (k+1) q A) :
    Differentiated D a k q A := by
  obtain ⟨C,c,v⟩ := m
  refine fun i => ⟨C,c,fun z g => ?_⟩
  have e : degree [some i] = 1 := rfl
  have t := whole_shift (v z g) [some i] (by rw [e]; omega)
  simp only [jet_append,e,Nat.add_sub_cancel] at t
  exact t

end Ricci5.Kummer.AxisChart
