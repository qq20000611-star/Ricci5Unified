import Ricci5.KummerCapTestStokes

/-! # Normal extension of all transverse test modes through the bolt -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.CapTest

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kato Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest
variable {u v : ℝ → ℝ}

open ShellTests

theorem amplitude (ha : 0 < a) :
    ContDiff ℝ 2 (fun s => modeAmplitude a (normalR a s)) :=
  contDiff_const.div ((by unfold normalR; fun_prop : ContDiff ℝ 2 (normalR a)).pow 4)
    (fun s => pow_ne_zero 4 (normalR_ne ha s))

def representative (ha : 0 < a) (v : Fin 3 → ℝ) : NormalTensor a (tensorMode a v) where
  tensor := normalCoefficient (modeMatrix v) (amplitude ha) (by
    intro y m
    rw [normalR_S (show a<y.1 from m.1).le]
    rfl)
  covariant := by
    intro i
    have d : ContDiff ℝ 1 (fun s => modeAmplitude a (normalR a s)) :=
      (amplitude ha).of_le (by norm_num)
    refine Fin.cases ?_ (fun n => ?_) i
    · refine normalCoefficient (modeMatrix v)
        ((contDiff_const (c:=(-4:ℝ)) |>.mul (rate_lift ha)).mul d) ?_
      intro y m
      have r : a<y.1 := m.1
      rw [tensorMode_nabla_zero ha (coords_chart m)]
      have e := discRoot_factored a (show 0≤normalS a y.1 from Real.sqrt_nonneg _)
      rw [normalR_S r.le] at e
      simp only [show coords y 0=y.1 from rfl,normalR_S r.le,radialRate,e]
    · refine normalCoefficient (matrixBracket (generator n) (modeMatrix v)) (d.mul (rate_lift ha)) ?_
      intro y m
      have r : a<y.1 := m.1
      rw [tensorMode_nabla_succ ha (coords_chart m),← smul_smul,regular_rate,smul_smul]
      have e := discRoot_factored a (show 0≤normalS a y.1 from Real.sqrt_nonneg _)
      rw [normalR_S r.le] at e
      simp only [show coords y 0=y.1 from rfl,normalR_S r.le,radialRate,e]

end Ricci5.CapTest
