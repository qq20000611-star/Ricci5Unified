import Ricci5.EguchiHansonCutMode
import Ricci5.EguchiHansonNormalMatrix

/-! Extension of cutoff period modes through the radial endpoint
r=a in normal coordinates. The unbounded third rate multiplies a
zero commutator, so only the smooth radial rate needs extension. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet AngularForms.RadialTest
open Ricci5.PeriodMoments.QuaternionFrame
variable {a R b : ℝ}
namespace ShellTests

def normalCoefficient {T : Field} {n : ℕ} {f : ℝ → ℝ} (A : Mat4)
    (d : ContDiff ℝ n f)
    (e : ∀ y∈regularBox a, T (coords y)=f (normalS a y.1) • A) : NormalMatrix a T n where
  val z := f (z 0) • A
  smooth i j := by
    change ContDiff ℝ n (fun z : Space4 => f (z 0)*A i j)
    exact (d.comp (contDiff_apply ℝ ℝ 0)).mul contDiff_const
  agrees := e
  phi _ _ _ _ _ _ := rfl
  psi _ _ _ _ _ _ := rfl

theorem normalR_ne (ha : 0<a) (s : ℝ) : normalR a s≠0 := by
  unfold normalR
  positivity

theorem normal_amplitude (ha : 0<a) (b R : ℝ) :
    ContDiff ℝ 2 (fun s => testAmplitude b R (normalR a s)) := by
  have hn : ContDiff ℝ 2 (normalR a) := by unfold normalR; fun_prop
  have hd : ContDiff ℝ 2 (fun s => cut R (normalR a s)) :=
    cutoff_two.comp (by fun_prop : ContDiff ℝ 2 (fun s => 2*normalR a s/R))
  exact hd.mul (contDiff_const.div (hn.pow 4) (fun s => pow_ne_zero 4 (normalR_ne ha s)))

theorem normal_velocity (ha : 0<a) (b R : ℝ) :
    ContDiff ℝ 1 (fun s => testD b R (normalR a s)) := by
  have hn : ContDiff ℝ 1 (normalR a) := by unfold normalR; fun_prop
  have u : ContDiff ℝ 1 (fun s => 2*normalR a s/R) := by fun_prop
  have hd : ContDiff ℝ 1 (fun s => cut R (normalR a s)) :=
    (cutoff_two.of_le (by norm_num : (1:WithTop ℕ∞)≤2)).comp u
  have d : ContDiff ℝ 1 (deriv Ricci5.Kummer.Radial.cutoff) := ContDiff.deriv' (by simpa using! cutoff_two)
  have k : ContDiff ℝ 1 (fun s => cutD R (normalR a s)) := (d.comp u).mul contDiff_const
  exact (k.sub ((contDiff_const.mul hd).div hn (normalR_ne ha))).mul
    (contDiff_const.div (hn.pow 4) (fun s => pow_ne_zero 4 (normalR_ne ha s)))

theorem vertical_bracket (v : Fin 3 → ℝ) : matrixBracket (generator 2) (modeMatrix v)=0 := by
  unfold matrixBracket modeMatrix
  rw [← Matrix.mul_assoc,show generator 2*rightQuaternion v=rightQuaternion v*generator 2
    from right_commutes _ _,sub_self]

theorem regular_rate (a r : ℝ) (n : Fin 3) (v : Fin 3 → ℝ) :
    rate a n r • matrixBracket (generator n) (modeMatrix v)=
      radialRate a r • matrixBracket (generator n) (modeMatrix v) := by
  by_cases h : n=2
  · rw [h,vertical_bracket,smul_zero,smul_zero]
  · simp [rate,h]

end ShellTests

end Ricci5.EguchiHanson.Link
