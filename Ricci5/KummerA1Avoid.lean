import Ricci5.KummerA1Algebra

/-! # Uniform separation from zero and control by another modulus -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p : ℝ} {F G : Scalar} {k n : ℕ} {i : Dir} {w : Word}


def Away (D : Set Y) (F : Scalar) := ∃ m : ℝ, 0 < m ∧ ∀ z ∈ D, m ≤ |F z|
def Positive (D : Set Y) (F : Scalar) := ∃ m : ℝ, 0 < m ∧ ∀ z ∈ D, m ≤ F z

def Dom (D : Set Y) (G F : Scalar) :=
  ∃ C : ℝ, 0 < C ∧ ∀ x ∈ D, ∀ y ∈ D, |G y-G x| ≤ C * |F y-F x|

theorem Dom.h (j : Dom D G F) (h : H D a F) : H D a G := by
  obtain ⟨C,c,v⟩ := j
  obtain ⟨M,_,b⟩ := h
  apply H.of_bound (C:=C*M)
  intro z x y l r d p
  rw [mul_assoc]
  exact (v z x y l).trans (mul_le_mul_of_nonneg_left (b x l d p) c.le)

theorem Dom.tick (j : Dom D G F) (h : Kt D a F) : Kt D a G := by
  obtain ⟨C,c,v⟩ := j
  obtain ⟨M,_,b⟩ := h
  apply Kt.of_bound (C:=C*M)
  intro z x y l r d p t
  rw [mul_assoc]
  exact (v z x y l).trans (mul_le_mul_of_nonneg_left (b x l d p t) c.le)

theorem Away.ne (h : Away D F) {z : Y} (u : z ∈ D) : F z ≠ 0 := by
  obtain ⟨_,j,k⟩ := h; exact abs_pos.mp (j.trans_le (k z u))
theorem Away.restrict (h : Away D F) (u : D' ⊆ D) : Away D' F := by
  obtain ⟨m,j,k⟩ := h; exact ⟨m,j,fun _ v => k _ (u v)⟩

theorem Positive.away (h : Positive D F) : Away D F := by
  obtain ⟨m,j,k⟩ := h
  exact ⟨m,j,fun _ v => (k _ v).trans (le_abs_self _)⟩
theorem Positive.pos (h : Positive D F) {z : Y} (u : z ∈ D) : 0 < F z := by
  obtain ⟨_,j,k⟩ := h; exact j.trans_le (k z u)
theorem Positive.restrict (h : Positive D F) (u : D' ⊆ D) : Positive D' F := by
  obtain ⟨m,j,k⟩ := h; exact ⟨m,j,fun _ v => k _ (u v)⟩

theorem Away.b (h : Away D F) : B D (F⁻¹) := by
  obtain ⟨m,j,k⟩ := h
  apply B.of_bound (C:=m⁻¹)
  intro z u
  rw [Pi.inv_apply,abs_inv]
  exact (inv_le_inv₀ (j.trans_le (k z u)) j).mpr (k z u)

theorem Away.dom (h : Away D F) : Dom D (F⁻¹) F := by
  obtain ⟨M,p,v⟩ := h.b
  refine ⟨M*M,by positivity,fun x j y l => ?_⟩
  have e : (F⁻¹) y - (F⁻¹) x = (F⁻¹) x * (F⁻¹) y * (F x-F y) := by
    have := h.ne j
    have := h.ne l
    simp only [Pi.inv_apply]
    field_simp
  rw [e,abs_mul,abs_mul,abs_sub_comm (F x)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (v _ j) (v _ l) (abs_nonneg _) p.le) (abs_nonneg _)

end Ricci5.Kummer.AxisChart
