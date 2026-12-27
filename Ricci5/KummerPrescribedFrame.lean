import Ricci5.KummerPeriodPreimage

/-! The normalizer at the solved input equals a square root at the target.
Its linear term and quadratic remainder are exact identities. -/
noncomputable section
open Matrix Filter Set Topology Metric
open scoped Matrix.Norms.Operator
namespace Ricci5.Kummer.PeriodChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
local notation "ω" => (⊤ : WithTop ℕ∞)

def targetFrame (x : ℝ × Labels) := frame ((-x.1) • scatter (changeLabels x.1 x.2))
def leading (q : Labels) := (1/2:ℝ) • scatter q
def firstCoeff (x : ℝ × Labels) := -(scatter x.2 * factor (argument x) * root (argument x))
def secondCoeff (x : ℝ × Labels) := (-1/2:ℝ) • (firstCoeff x * firstCoeff x)

theorem target_identity (a : ℝ) (p u : Labels) :
    normalizer a (p + preimageShift a p u) = targetFrame (a^4,p+u) := by
  rw [shift_identity]
  rfl

theorem leading_entry (q : Labels) (i j : Fin 3) :
    leading q i j = (∑ b, q b i * q b j)/4 := by
  rw [leading,Matrix.smul_apply,smul_eq_mul,scatter_entry]
  ring

private theorem comparison : ∀ᶠ X in 𝓝 (0:Mat), Xᵀ = X →
    let A := frame (-(frame X * X * (frame X)ᵀ))
    A = root X ∧ A * A = 1 + X ∧ A - 1 = -(X * factor X * root X) := by
  have hu : ∀ᶠ X in 𝓝 (0:Mat), IsUnit (root X) :=
    root_smooth.continuousAt.eventually (Units.isOpen.eventually_mem (by simp))
  filter_upwards [frame_normalization,frame_difference,root_square,hu] with X norm diff sq u
  intro sym A
  have h : frame X * root X = 1 :=
    Matrix.nonsing_inv_mul _ ((root X).isUnit_iff_isUnit_det.mp u)
  have e : A = root X := (Matrix.right_inv_eq_left_inv h (norm sym).2.2).symm
  rw [e,←diff,sub_mul,h,one_mul,neg_sub]
  exact ⟨rfl,sq,rfl⟩

def Expansion (x : ℝ × Labels) : Prop :=
  targetFrame x = root (argument x) ∧
  targetFrame x * targetFrame x = 1 + argument x ∧
  ContDiffAt ℝ ω firstCoeff x ∧ ContDiffAt ℝ ω secondCoeff x ∧
  targetFrame x - 1 = x.1 • firstCoeff x ∧
  targetFrame x - 1 - x.1 • leading x.2 = x.1^2 • secondCoeff x

theorem expansion_at_zero (q : Labels) : ∀ᶠ x in 𝓝 ((0:ℝ),q), Expansion x := by
  have ht : Tendsto argument (𝓝 ((0:ℝ),q)) (𝓝 0) := by
    simpa [argument] using! (argument_smooth.continuous.tendsto (0,q))
  filter_upwards [ht.eventually comparison,ht.eventually (root_smooth.eventually (by simp)),
    ht.eventually (factor_smooth.eventually (by simp))] with x hc hr hf
  have s : (argument x)ᵀ = argument x := by rw [argument,transpose_smul,scatter_symm]
  have f : targetFrame x = frame (-(frame (argument x) * argument x * (frame (argument x))ᵀ)) := by
    rw [targetFrame,changeLabels,scatter_act,neg_smul,←smul_mul_assoc,←mul_smul_comm]
    rfl
  obtain ⟨e,esq,d⟩ := hc s
  change frame _ = _ at e
  rw [←f] at e esq d
  have sm : ContDiffAt ℝ ω firstCoeff x :=
    (((scatter_smooth.contDiffAt.comp x contDiffAt_snd).mul
      (hf.comp x argument_smooth.contDiffAt)).mul (hr.comp x argument_smooth.contDiffAt)).neg
  have sm2 : ContDiffAt ℝ ω secondCoeff x := (sm.mul sm).const_smul _
  have fd : targetFrame x - 1 = x.1 • firstCoeff x := by
    rw [d,firstCoeff,smul_neg,←smul_mul_assoc,←smul_mul_assoc]
    rfl
  refine ⟨e,esq,sm,sm2,fd,?_⟩
  have pol : (targetFrame x-1)*(targetFrame x-1) =
      argument x - ((targetFrame x-1)+(targetFrame x-1)) := by
    rw [sub_mul,mul_sub,esq,mul_one,one_mul]
    abel
  rw [fd,smul_mul_assoc,mul_smul_comm,smul_smul,←sq] at pol
  rw [secondCoeff,smul_comm (x.1^2) (-1/2:ℝ),pol,fd,leading,argument]
  module

end Ricci5.Kummer.PeriodChart
