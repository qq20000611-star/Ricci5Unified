import Ricci5.KummerA5SummableJet

/-! # Integration in physical lag with absolute convergence of differentiated kernels -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def integrand (p : Params) (f : Fn) (u : Point) (j : ℕ) (h x : ℝ) :=
  iteratedDeriv j (gaussian p.a h) x * f (u.1-h,u.2-x)
def lagJet (p : Params) (f : Fn) (u : Point) (j : ℕ) (h : ℝ) :=
  ∫ x, integrand p f u j h x
def lagAbs (p : Params) (f : Fn) (u : Point) (j : ℕ) (h : ℝ) :=
  ∫ x, |integrand p f u j h x|
def past (p : Params) (u : Point) := Ioc 0 (u.1-p.t₀)

variable {p : Params} {f : Fn} {u : Point} {j : ℕ} {h : ℝ}

theorem integrand_reweight (p : Params) (f : Fn) (u : Point) (j : ℕ)
    (d : 0 < h) (x : ℝ) :
    integrand p f u j h x = gaussian p.a h x * reweight p f u j (u.1-h,u.2-x) := by
  simp only [reweight,ratio,sub_sub_cancel,integrand]
  rw [←mul_assoc,mul_div_cancel₀ _ (gaussian_pos p d x).ne']

theorem lag_jet_eq (f : Fn) (a : u ∈ p.strip) (j : ℕ) (d : h ∈ past p u) :
    lagJet p f u j h = marginalHeat p (reweight p f u j) u h := by
  rw [←convolution_eq _ a d]
  simp only [lagJet,integrand_reweight _ _ _ _ d.1,convolution]

theorem lag_abs_eq (f : Fn) (a : u ∈ p.strip) (j : ℕ) (d : h ∈ past p u) :
    lagAbs p f u j h = marginalHeat p (fun x => |reweight p f u j x|) u h := by
  rw [←convolution_eq _ a d]
  simp only [lagAbs,integrand_reweight _ _ _ _ d.1,abs_mul,abs_of_pos (gaussian_pos p d.1 _),
    convolution]

namespace AbsoluteJet
variable (a : AbsoluteJet p f u j)
include a

theorem abs_profile (i : ℕ) :
    Integrable (profile p (fun x => |reweight p f u j x|) u (level p i)) ∧
      (∫ h, profile p (fun x => |reweight p f u j x|) u (level p i) h) =
        packetMass p f u j (level p i) := by
  rw [packetMass_eq _ _ _ _ (level_pos _ _)]
  apply integral_profile (level_pos _ _)
  change Integrable (packetFn _ _ _ _ 0)
  rw [funext (packet_abs _ _ _ _)]
  exact (a.temp.reweight_int u (level_pos p i) j).abs

theorem jet_profile (i : ℕ) :
    Integrable (profile p (reweight p f u j) u (level p i)) ∧
      (∫ h, profile p (reweight p f u j) u (level p i) h) = wave p f (level p i) j u := by
  rw [←wave_reweight _ _ _ (level_pos _ _)]
  exact integral_profile (level_pos _ _) (a.temp.reweight_int _ (level_pos _ _) _)

theorem sum_profile :
    Summable fun i => ∫ h, ‖profile p (reweight p f u j) u (level p i) h‖ := by
  apply Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) _ a.sum
  intro i
  exact (integral_mono (a.jet_profile i).1.norm (a.abs_profile i).1
    (profile_major _ _ _ _)).trans_eq (a.abs_profile i).2

theorem abs_lag : IntegrableOn (lagAbs p f u j) (past p u) := by
  let g := fun x => |reweight p f u j x|
  have e := funext (fun t => (profile_sum g a.mem t).tsum_eq)
  apply IntegrableOn.congr_fun (f:=marginalHeat p g u) _
    (fun _ l => (lag_abs_eq f a.mem j l).symm) measurableSet_Ioc
  rw [past,←integrable_indicator_iff measurableSet_Ioc,←e]
  apply integrable_series (fun i => (a.abs_profile i).1)
  apply a.sum.congr
  intro i
  rw [←(a.abs_profile i).2]
  apply integral_congr_ae
  filter_upwards with h
  exact (Real.norm_of_nonneg ((norm_nonneg _).trans
    (profile_major p (reweight p f u j) u (level p i) h))).symm

theorem lag_integral :
    IntegrableOn (lagJet p f u j) (past p u) ∧
      flow p f j u = ∫ h in past p u, lagJet p f u j h := by
  let g := reweight p f u j
  have m i := (a.jet_profile i).1
  have e := funext (fun t => (profile_sum g a.mem t).tsum_eq)
  have h : EqOn (marginalHeat p g u) (lagJet p f u j) (past p u) :=
    fun _ d => (lag_jet_eq f a.mem j d).symm
  constructor
  · apply IntegrableOn.congr_fun _ (fun t m => h m) measurableSet_Ioc
    rw [past,←integrable_indicator_iff measurableSet_Ioc,←e]
    exact integrable_series m a.sum_profile
  have z := integral_tsum_of_summable_integral_norm m a.sum_profile
  rw [e,integral_indicator measurableSet_Ioc] at z
  simp_rw [(a.jet_profile _).2] at z
  exact z.trans (setIntegral_congr_fun measurableSet_Ioc h)
end AbsoluteJet

end Ricci5.Kummer.Terminal
