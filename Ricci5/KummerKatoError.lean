import Ricci5.KummerKatoRadialLap

/-! # Support and uniform critical bound for the error of the truncated pole -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest
variable {u v : ℝ → ℝ}

def err (n : ℕ) (r : ℝ) := lap r (probeD n r) (probeDD n r) + 8/r^6 * probe n r

theorem err_formula (h : 0 < r) (n : ℕ) :
    err n r = ((1-1/r^4)*cutDD (2*unit n) r +
      (5/r^4-1)*cutD (2*unit n) r/r) * (1/r^2) := by
  unfold err lap probeD probeDD probe
  field_simp
  ring

theorem err_off (p : 0 < r) (h : r < unit n ∨ 2*unit n < r) : err n r = 0 := by
  have s := unit_pos n
  have b : 2*r/(2*unit n)<1 ∨ 2<2*r/(2*unit n) := by
    rw [div_lt_one (by positivity),lt_div_iff₀ (by positivity)]
    rcases h with h|h <;> [left;right] <;> linarith
  rw [err_formula p,cutDD,cutD,(derivatives_off b).1,(derivatives_off b).2]
  ring

theorem probe_off (h : 2*unit n < r) : probe n r = 0 ∧ probeD n r = 0 := by
  have s := unit_pos n
  have b : 2 < 2*r/(2*unit n) := by rw [lt_div_iff₀ (by positivity)]; linarith
  simp [probe,probeD,cut,cutD,cutoff_outer b.le,deriv_cutoff_outer b]

theorem err_bound (h : 1 < r) (u : unit n ≤ r) (hM : 0 ≤ M)
    (b : ∀ t, |deriv cutoff t|≤M ∧ |deriv (deriv cutoff) t|≤M) :
    |err n r| ≤ 6*M/unit n^4 := by
  have s := unit_pos n
  have p := zero_lt_one.trans h
  have l : 1/r^4 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ h.le)
  have g : 0 ≤ 1/r^4 := by positivity
  have k : |1-1/r^4|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have eq : 5/r^4 = 5*(1/r^4) := by ring
  have j : |5/r^4-1|≤5 := abs_le.mpr ⟨by linarith,by linarith⟩
  have q := mul_le_mul k (mul_le_mul_of_nonneg_right (b (2*r/(2*unit n))).2
    (sq_nonneg (2/(2*unit n)))) (by positivity) (by norm_num)
  have z := mul_le_mul j (mul_le_mul_of_nonneg_right (b (2*r/(2*unit n))).1
    (by positivity : 0 ≤ 2/(2*unit n))) (by positivity) (by norm_num)
  have d := div_le_div₀ (by positivity : 0≤5*(M*(2/(2*unit n)))) z s u
  have a := div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ s.le u 2)
  rw [err_formula p,abs_mul,abs_of_pos (by positivity : 0 < 1/r^2)]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans ?_
  simp only [cutD,cutDD,abs_div,abs_mul,abs_of_pos p,abs_of_pos s,
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg (2/(2*unit n)))]
  refine (mul_le_mul (add_le_add q d) a (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

end Ricci5.Kato
