import Ricci5.KummerA1Shorten

/-! # Four-component Volterra system and its operator norm -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

abbrev N := Fin 4
abbrev VecPath := N → Track
abbrev CoeffPath := N → N → Track

def drive (M : CoeffPath) (A : VecPath) : VecPath :=
  fun i => volterra (∑ j, M i j * A j)

theorem drive_bound (M : CoeffPath) (A : VecPath) : ‖drive M A‖ ≤ 4 * ‖M‖ * ‖A‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  refine (volterra_le _).trans ((norm_sum_le _ _).trans ?_)
  apply le_trans (b:=∑ _ : N, ‖M‖ * ‖A‖)
  · refine Finset.sum_le_sum (fun j _ => ?_)
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)) (norm_le_pi_norm A j)
        (norm_nonneg _) (norm_nonneg _))
  simp [N,mul_assoc]

def system : CoeffPath →L[ℝ] VecPath →L[ℝ] VecPath := by
  have p : ∀ (M L : CoeffPath) A, drive (M+L) A = drive M A + drive L A := by
    intros; funext i; simp [drive,add_mul,Finset.sum_add_distrib]
  have q : ∀ c : ℝ, ∀ M A, drive (c • M) A = c • drive M A := by
    intros; funext i; simp [drive,←Finset.smul_sum]
  have r : ∀ M A B, drive M (A+B) = drive M A + drive M B := by
    intros; funext i; simp [drive,mul_add,Finset.sum_add_distrib]
  have s : ∀ c : ℝ, ∀ M A, drive M (c • A) = c • drive M A := by
    intros; funext i; simp [drive,←Finset.smul_sum]
  exact LinearMap.mkContinuous₂ (σ₁₃:=RingHom.id ℝ) (σ₂₃:=RingHom.id ℝ)
    (E:=CoeffPath) (F:=VecPath) (G:=VecPath) (LinearMap.mk₂ ℝ drive p q r s)
    4 drive_bound

theorem system_eval (M : CoeffPath) (A : VecPath) (i : N) :
    system M A i = volterra (∑ j, M i j * A j) := rfl

theorem system_norm (M : CoeffPath) : ‖system M‖ ≤ 4 * ‖M‖ :=
  (system M).opNorm_le_bound (by positivity) (drive_bound M)

end Ricci5.Kummer.AxisChart
