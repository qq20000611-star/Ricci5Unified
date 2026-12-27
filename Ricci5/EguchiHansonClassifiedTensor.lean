import Ricci5.EguchiHansonModeBridge

/-! Closed, regular components give an actual tensor in the kernel of
the previously computed Lichnerowicz operator. The three coefficients
are global constants and are determined by the three bolt periods. -/
noncomputable section
open Matrix Set
open scoped Quaternion InnerProductSpace
namespace Ricci5.EguchiHanson.Link
open AngularForms PeriodForm Ricci5.PeriodMoments.QuaternionFrame

theorem adapted_sum (ψ : ℝ) (W : Fin 3 → Columns) :
    adaptedEntries ψ (∑ i, W i)=∑ i, adaptedEntries ψ (W i) := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  unfold adaptedEntries
  rw [entries_add,entries_add,Matrix.mul_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul]

theorem mode_sum (a : ℝ) (x : Space4) (W : Fin 3 → Vec) (c : Fin 3 → ℝ) :
    tensorMode a (∑ i, c i • W i) x=∑ i, c i • tensorMode a (W i) x := by
  have lin : rightQuaternion (∑ i, c i • W i)=∑ i, c i • rightQuaternion (W i) := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [rightQuaternion,Fin.sum_univ_three] <;> ring
  unfold tensorMode modeMatrix
  rw [lin,Finset.sum_mul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul,smul_comm]

def periodVector (B : Fin 3 → Family) : Vec :=
  ∑ i, (period (B i)/Real.pi) • signedAxis i

def inAdaptedFrame (Q : Fin 3 → Coeff) (x : ℝ × Angle) : Mat4 :=
  adaptedEntries x.2.2.2 (∑ i, rotatedMode x.2.2.2 (Q i x) i)

theorem classified_tensor {a : ℝ} (ha : 0<a) {Q : Fin 3 → Coeff} {U B : Fin 3 → Family}
    (h : ∀ i, RegularPair a (Q i) (U i) (B i)) :
    (∀ x∈inside, inAdaptedFrame Q x=tensorMode a (periodVector B) (point a x.1 x.2)) ∧
    (∀ y∈chart a, tensorLichnerowicz a (tensorMode a (periodVector B)) y=0) := by
  refine ⟨?_,fun _ m => tensorMode_kernel ha m _⟩
  obtain ⟨c,ec,eq⟩ := three_modes ha h (fun x => x.2.2.2)
  intro x m
  rw [inAdaptedFrame,(eq x m).2,adapted_sum,periodVector,mode_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [adapted_smul]
  let y := point a x.1 x.2
  change c i • adaptedEntries (y 3) (rotatedMode (y 3) (periodQuaternion a (y 0)) i)=_
  rw [projected_mode,smul_smul,ec]
  rw [show period (B i)/(Real.pi*a^2)*a^2=period (B i)/Real.pi by field_simp]

end Ricci5.EguchiHanson.Link
