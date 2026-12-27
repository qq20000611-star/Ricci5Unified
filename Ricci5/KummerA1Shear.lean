import Ricci5.KummerA1Transverse

/-! # A Riemannian metric with a single symmetric mixed pair -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

open scoped Matrix
variable {F H Z : Scalar} {G : MF Ix} {A M P Q : MF N} {D : Set Y} {a d r c ε S T L : ℝ}
  {i j l : N} {b : Ix} {z y : Y} {W : VF Ix} {φ : Position}

abbrev off (b c : Ix) := (b=0 ∧ c=(0:N).succ) ∨ (c=0 ∧ b=(0:N).succ)

def shear (F : Scalar) : MF Ix :=
  fun b c => if off b c then F else fun _ => if b=c then 1 else 0

theorem off_ne {b c : Ix} (h : off b c) : b ≠ c := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem shear_sym (F : Scalar) (D : Set Y) : Sym D (shear F) := by
  intro z _ b c
  simp only [shear,show off b c ↔ off c b from or_comm,eq_comm (a:=b) (b:=c)]

theorem shear_invariant (h : Reg unitCyl a 3 F) (p : HasParity unitCyl (-1) F)
    (t : Bdd unitCyl F (1/10)) : Invariant unitCyl a 3 (shear F) := by
  refine ⟨⟨?_,shear_sym _ _,1/2,by norm_num,fun z e => ?_⟩,?_⟩
  · intro b c
    unfold shear
    split
    · exact h
    exact Reg.const _ _ _ _
  · apply elliptic_near_identity
    intro b c
    rw [mat_apply,shear,Matrix.one_apply]
    split
    · next v => simpa only [off_ne v,↓reduceIte,sub_zero] using t z e
    simp
  intro b c z e
  unfold shear
  split
  · next v =>
    rcases v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simpa [reflectSign] using p z e
  by_cases u : b=c
  · subst b; simp
  simp [u]

def scaledField (ε : ℝ) (F : Scalar) := fun z => ε * F z

theorem shear_small (h : Reg unitCyl a 3 F) (p : HasParity unitCyl (-1) F) :
    ∃ ε, 0 < ε ∧ Invariant unitCyl a 3 (shear (scaledField ε F)) := by
  obtain ⟨C,c,b⟩ := h.b
  refine ⟨1/10/C,by positivity,shear_invariant (h.smul _) (fun z e => ?_) (fun z e => ?_)⟩
  · unfold scaledField; rw [p z e]; ring
  rw [scaledField,abs_mul,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (b z e) (by positivity)).trans_eq (div_mul_cancel₀ _ c.ne')

end Sharp

end Ricci5.Kummer.AxisChart
