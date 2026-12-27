import Ricci5.EguchiHansonRadialOperator
import Ricci5.EguchiHansonRadialTestCut

/-! Exact action of the tensor operator on the three cutoff modes.
The amplitude is that of the normalized tests in the material frame. -/
noncomputable section
open Matrix Set Filter Topology Function
namespace Ricci5.EguchiHanson.AngularForms.RadialTest
open PeriodForm LocalMetric
variable {a r : ℝ} {x : Space4} {f f' : ℝ → ℝ} {u : ℝ}

variable {R b : ℝ}

def testAmplitude (b R r : ℝ) := cut R r*(b/r^4)
def testD (b R r : ℝ) := (cutD R r-4*cut R r/r)*(b/r^4)
def testDD (b R r : ℝ) := (cutDD R r-8*cutD R r/r+20*cut R r/r^2)*(b/r^4)

theorem power_deriv (hr : 0<r) (b : ℝ) :
    HasDerivAt (fun s => b/s^4) (-4*(b/r^4)/r) r := by
  apply ((hasDerivAt_const r b).div ((hasDerivAt_id' r).pow 4) (pow_ne_zero 4 hr.ne')).congr_deriv
  dsimp
  field_simp
  ring

theorem test_deriv (hr : 0<r) (b R : ℝ) :
    HasDerivAt (testAmplitude b R) (testD b R r) r := by
  apply ((cut_deriv R r).mul (power_deriv hr b)).congr_deriv
  unfold testD
  ring

theorem testD_deriv (hr : 0<r) (b R : ℝ) :
    HasDerivAt (testD b R) (testDD b R r) r := by
  have d := (cutD_deriv R r).sub (((cut_deriv R r).const_mul 4).div
    (hasDerivAt_id' r) hr.ne')
  apply (d.mul (power_deriv hr b)).congr_deriv
  unfold testDD
  dsimp
  field_simp
  ring

def errorFactor (a R r : ℝ) :=
  (1-(a/r)^4)*cutDD R r+(9*(a/r)^4-5)*cutD R r/r

theorem test_lich (ha : 0<a) (hx : x∈chart a) (v : Fin 3 → ℝ) (b R : ℝ) :
    tensorLichnerowicz a (mode (testAmplitude b R) v) x=
      (errorFactor a R (x 0)*(b/(x 0)^4)) • modeMatrix v := by
  rw [lich ha hx (fun r hr => test_deriv (ha.trans hr) b R)
    (testD_deriv (ha.trans hx.1) b R)]
  congr 1
  have z := (ha.trans hx.1).ne'
  unfold testAmplitude testD testDD radialOperator errorFactor
  field_simp
  ring

theorem normalized_lich (ha : 0<a) (hx : x∈chart a) (v : Fin 3 → ℝ) (R : ℝ) :
    tensorLichnerowicz a (fun y => cut R (y 0) • (a^2 • tensorMode a v y)) x=
      errorFactor a R (x 0) • (a^2 • tensorMode a v x) := by
  have m : (fun y => cut R (y 0) • (a^2 • tensorMode a v y))=mode (testAmplitude (a^4) R) v := by
    funext y
    simp only [mode,tensorMode,modeAmplitude,testAmplitude,smul_smul]
    congr 1
    ring
  rw [m,test_lich ha hx,tensorMode,modeAmplitude,smul_smul,smul_smul]
  congr 1
  ring

end Ricci5.EguchiHanson.AngularForms.RadialTest
