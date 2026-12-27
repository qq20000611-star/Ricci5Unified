import Ricci5.EguchiHansonFrameBridge

/-! Identification of each projected mode with one of the verified
solutions of the tensor Lichnerowicz equation in its own adapted frame. -/
noncomputable section
open Matrix Set
open scoped Quaternion InnerProductSpace
namespace Ricci5.EguchiHanson.Link
open AngularForms PeriodForm Ricci5.PeriodMoments.QuaternionFrame

def signedAxis : Fin 3 → Vec :=
  ![![-1,0,0],![0,1,0],![0,0,1]]

def adaptedEntries (ψ : ℝ) (C : Columns) := transition ψ*entries C*(transition ψ)ᵀ

private def rotatingK (ψ : ℝ) : Fin 3 → Mat4 :=
  ![Real.cos ψ • coefficientsK 0-Real.sin ψ • coefficientsK 1,
    Real.sin ψ • coefficientsK 0+Real.cos ψ • coefficientsK 1,coefficientsK 2]

theorem rotating_entries (ψ : ℝ) (k : Fin 3) :
    entries (rotatedMode ψ (frame 3) k)=rotatingK ψ k := by
  fin_cases k <;> simp [rotatedMode,rotatingK,entries_add,entries_sub,entries_smul,entries_K]

set_option maxHeartbeats 3500000 in
private theorem intertwine (ψ : ℝ) (k : Fin 3) :
    transition ψ*rotatingK ψ k=modeMatrix (signedAxis k)*transition ψ := by
  have cs : Real.cos ψ^2=1-Real.sin ψ^2 := by linarith [Real.sin_sq_add_cos_sq ψ]
  funext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp (config:={decide:=true}) [transition,rotatingK,coefficientsK,modeMatrix,signedAxis,
      rightQuaternion,generator,LocalMetric.quaternionMatrix,Matrix.mul_apply,Fin.sum_univ_four,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,smul_eq_mul,Fin.ext_iff] <;>
    nlinarith only [cs]

theorem adapted_K (ψ : ℝ) (k : Fin 3) :
    adaptedEntries ψ (rotatedMode ψ (frame 3) k)=modeMatrix (signedAxis k) := by
  rw [adaptedEntries,rotating_entries,intertwine,transition_symm,Matrix.mul_assoc,transition_square,
    Matrix.mul_one]

theorem adapted_smul (ψ t : ℝ) (C : Columns) :
    adaptedEntries ψ (t • C)=t • adaptedEntries ψ C := by
  rw [adaptedEntries,entries_smul,Matrix.mul_smul,Matrix.smul_mul,adaptedEntries]

theorem projected_mode (a : ℝ) (x : Space4) (k : Fin 3) :
    adaptedEntries (x 3) (rotatedMode (x 3) (periodQuaternion a (x 0)) k)=
      a^2 • tensorMode a (signedAxis k) x := by
  rw [periodQuaternion,rotated_smul,adapted_smul,adapted_K,tensorMode,smul_smul,modeAmplitude,
    show (a/x 0)^4=a^2*(a^2/x 0^4) by rw [div_pow]; ring]

end Ricci5.EguchiHanson.Link
