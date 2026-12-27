import Ricci5.KummerALESignedMass

/-! # Exact density and cutoff losses for the two radial weights -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.PeriodForm

def shell (a : ℝ) (v : Spin) (A : Mat4) (r : ℝ) :=
  (∑ i, ∑ j, (modeAmplitude a r • tensor v) i j * A i j) * linkVolume a r

theorem shell_eq (ha : 0 < a) (h : a < r) (v : Spin) (A : Mat4) :
    shell a v A r = 4*modeAmplitude a r * (v ⬝ᵥ coefficient A) * (Real.pi^2*r^3) := by
  rw [shell,pairing_scaled,linkVolume_eq ha h]

theorem shell_scaled (ha : 0 < a) (h : a < r) (v w : Spin) :
    shell a v (modeAmplitude a r • tensor w) r = radialEnergy a r * (v ⬝ᵥ w) := by
  rw [shell_eq ha h,coefficient_smul,recover,dotProduct_smul,smul_eq_mul]
  have p := ha.trans h
  norm_num [modeAmplitude,radialEnergy,_root_.zpow_neg]
  field_simp

theorem signed_tail (ha : 0 < a) (k : a ≤ r) :
    ∫ y in Ioi r, signedMass a y = Real.pi^2*((a/r)^4-(a/r)^8) := by
  simp_rw [split_mass]
  rw [integral_sub ((radialEnergy_integrable ha).mono_set (Ioi_subset_Ioi k))
    ((high_integrable ha).mono_set (Ioi_subset_Ioi k)),
    radialEnergy_tail a (ha.trans_le k),high_tail a (ha.trans_le k)]
  ring

theorem signed_le (ha : 0 < a) (h : a < r) : |signedMass a r| ≤ radialEnergy a r := by
  have p := ha.trans h
  have k : a^4/r^4 ≤ 1 := (div_le_one (by positivity)).mpr (by gcongr)
  have q : 0 ≤ radialEnergy a r := by unfold radialEnergy; positivity
  rw [signedMass,abs_mul,abs_of_nonneg q]
  apply mul_le_of_le_one_right q
  rw [abs_le]
  constructor
  · linarith only [show 2*a^4/r^4 = 2*(a^4/r^4) by ring,k]
  · exact sub_le_self _ (by positivity)

end Ricci5.ALE
