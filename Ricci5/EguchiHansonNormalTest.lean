import Ricci5.EguchiHansonRadialNormal

/-! The normalized physical tests satisfy the normal extension and
symmetry conditions of the L² graph theorem. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet AngularForms.RadialTest
variable {a R b : ℝ}
namespace ShellTests


theorem speed_lift (ha : 0<a) : ContDiff ℝ 1 (fun s => s*smoothDisc a s/(normalR a s)^2) :=
  (contDiff_id.mul (smoothDisc_diff ha)).div
    ((by unfold normalR; fun_prop : ContDiff ℝ 1 (normalR a)).pow 2)
    (fun s => pow_ne_zero 2 (normalR_ne ha s))

theorem rate_lift (ha : 0<a) : ContDiff ℝ 1 (fun s => s*smoothDisc a s/(normalR a s)^3) :=
  (contDiff_id.mul (smoothDisc_diff ha)).div
    ((by unfold normalR; fun_prop : ContDiff ℝ 1 (normalR a)).pow 3)
    (fun s => pow_ne_zero 3 (normalR_ne ha s))

def normal_test (ha : 0<a) (b R : ℝ) (v : Fin 3 → ℝ) :
    NormalTensor a (mode (testAmplitude b R) v) where
  tensor := normalCoefficient (modeMatrix v) (normal_amplitude ha b R) (by
    intro y m
    rw [normalR_S (show a<y.1 from m.1).le]
    rfl)
  covariant := by
    intro i
    refine Fin.cases ?_ (fun n => ?_) i
    · refine normalCoefficient (modeMatrix v) ((normal_velocity ha b R).mul (speed_lift ha)) ?_
      intro y m
      have r : a<y.1 := m.1
      have p : coords y∈chart a := ⟨m.1,m.2.1⟩
      unfold mode
      rw [radialNabla_zero ha p (test_deriv (ha.trans p.1) b R)]
      have e := discRoot_factored a (show 0≤normalS a y.1 from Real.sqrt_nonneg _)
      rw [normalR_S r.le] at e
      change (testD b R y.1*(radialLength a y.1)⁻¹) • modeMatrix v=_
      simp only [Pi.mul_apply,normalR_S r.le,radialLength,inv_div,e]
    · refine normalCoefficient (matrixBracket (generator n) (modeMatrix v))
        (((normal_amplitude ha b R).of_le (by norm_num)).mul (rate_lift ha)) ?_
      intro y m
      have r : a<y.1 := m.1
      have p : coords y∈chart a := ⟨m.1,m.2.1⟩
      unfold mode
      rw [radialNabla_succ ha p (test_deriv (ha.trans p.1) b R),←smul_smul,regular_rate,smul_smul]
      have e := discRoot_factored a (show 0≤normalS a y.1 from Real.sqrt_nonneg _)
      rw [normalR_S r.le] at e
      change (testAmplitude b R y.1*radialRate a y.1) • _=_
      simp only [Pi.mul_apply,normalR_S r.le,radialRate,e]

theorem mode_sym (f : ℝ → ℝ) (v) (p) : (mode f v p)ᵀ=mode f v p := by
  simp only [mode,transpose_smul,(modeMatrix_symmetric_tracefree v).1]

theorem mode_trace (f : ℝ → ℝ) (v) (p) : Matrix.trace (mode f v p)=0 := by
  simp only [mode,trace_smul,(modeMatrix_symmetric_tracefree v).2,smul_zero]

end ShellTests

end Ricci5.EguchiHanson.Link
