import Ricci5.KummerBoltFrameNormal

/-! # Pasting local smooth data without assuming regularity at excluded poles -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltFrame

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet Matrix
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate
variable {a r s t w : ℝ} {x y z v : Space4} {p j : C2} {d : Bool} {i : Fin 4}

open EguchiHanson.Link PeriodForm
variable {n : ℕ} {u : EulerShell} {Z : FrameJet.Field}

variable {F : Probe} {j : Fin 4}

theorem smooth_χ : ContDiff ℝ n χ :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (((smooth_den false).of_le (by simp : (n:ℕ∞ω) ≤ ∞)).pow 2)).sub
      contDiff_const)

theorem poles (x : Space4) : den false x ^ 2 + den true x ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

theorem paste (h : ∀ d, den d x ≠ 0 → ContDiffAt ℝ n (fun y => raw F d a y i j) x) :
    ContDiffAt ℝ n (fun y => result F a y i j) x := by
  have k : Continuous (fun y => 2 * den false y ^ 2 - 1/2) := by fun_prop
  have l := poles x
  by_cases b : den false x = 0
  · rw [b] at l
    refine (h true (by intro e; rw [e] at l; norm_num at l)).congr_of_eventuallyEq ?_
    have q : 2 * den false x ^ 2 - 1/2 < 0 := by rw [b]; norm_num
    filter_upwards [k.continuousAt.eventually (gt_mem_nhds q)] with y m
    simp only [result,χ,Real.smoothTransition.zero_of_nonpos (le_of_lt m)]
    simp
  by_cases c : den true x = 0
  · rw [c] at l
    refine (h false b).congr_of_eventuallyEq ?_
    have q : 1 < 2 * den false x ^ 2 - 1/2 := by linarith
    filter_upwards [k.continuousAt.eventually (lt_mem_nhds q)] with y m
    simp only [result,χ,Real.smoothTransition.one_of_one_le (le_of_lt m)]
    simp
  exact (smooth_χ.contDiffAt.mul (h false b)).add
    ((contDiffAt_const.sub smooth_χ.contDiffAt).mul (h true c))

end Ricci5.BoltFrame
