import Ricci5.KummerALEPairing
import Ricci5.EguchiHansonKernelDivergence

/-! # Testing against the Riemannian Euler volume measure -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.PeriodForm OrthogonalSlice
variable {V Y : Space4 → Space4} {f g : Space4 → ℝ} {i j : Fin 4} {k : Fin 3}

variable {Q R : ℝ → Mat4} {C D L N : Mat4} {P G : Space4 → Mat4}

variable {B : ℝ → ℝ} {A : ℝ → Spin}

open AngularForms.FrameJet
variable {f g : ℝ → ℝ} {U W : ℝ → Spin} {z : ℝ}

def moment (a : ℝ) (v : Spin) (G : Space4 → Mat4) :=
  ∫ y, test a v G (coords y) ∂metricEndVolume a a

theorem in_radius (ha : 0 < a) (F : EulerShell → ℝ) (g : ℝ → ℝ)
    (e : ∀ y ∈ regularBox a, F y = g y.1) :
    (∫ y, F y ∂metricEndVolume a a) = ∫ r in Ioi a, g r * linkVolume a r := by
  have z : F =ᵐ[metricEndVolume a a] fun y => g y.1 := (ae_box ha).mono e
  have m : Measurable radialJacobian := by unfold radialJacobian; fun_prop
  rw [integral_congr_ae z,endVolume_eq ha le_rfl,endMeasure,
    integral_withDensity_eq_integral_toReal_smul m (ae_of_all _ (fun y => ENNReal.ofReal_lt_top))]
  let u r := g r * linkVolume a r
  have r : (fun y : EulerShell => (radialJacobian y).toReal • g y.1)=ᵐ[tailBase a]
      fun y => u y.1 := by
    have l : ∀ᵐ y ∂tailBase a, a<y.1 :=
      (Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Ioi a)) (ν:=angularLaw)).ae
        (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
    filter_upwards [l] with y p
    have h := ha.trans p
    rw [radialJacobian,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    dsimp only [u]
    rw [linkVolume_eq ha p,mul_comm]
  rw [integral_congr_ae r,tailBase,integral_fun_fst (μ:=volume.restrict (Ioi a))
    (ν:=angularLaw) u,probReal_univ,one_smul]

theorem moment_eq (ha : 0 < a) {M : ℝ → Mat4}
    (e : ∀ y ∈ chart 0, G y = inBasis (E (a^2) y) (M (rad (a^2) (y 0)))) :
    moment a v G = ∫ r in Ioi a, shell a v (M r) r :=
  in_radius ha (fun y => test a v G (coords y)) (radialValue a v M)
    fun _ p => radial_test ha (coords_chart p) e

theorem gram (ha : 0 < a) (u v : Spin) :
    moment a v (TT (a^2) u) = Real.pi^2 * (v ⬝ᵥ u) := by
  rw [moment_eq ha (G:=TT (a^2) u) (M:=fun r => modeAmplitude a r • tensor u) (fun _ _ => rfl)]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi
    (g:=fun r => radialEnergy a r * (v ⬝ᵥ u)) (fun _ p => shell_scaled ha p v u)) ?_
  rw [integral_mul_const,radialEnergy_tail a ha,div_self ha.ne',one_pow,mul_one]

end Ricci5.ALE
