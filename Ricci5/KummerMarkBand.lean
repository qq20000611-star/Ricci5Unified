import Ricci5.KummerALETiltBounds
import Ricci5.KummerALEPhase
import Ricci5.KummerFramingEstimates

/-! # A smooth two-sided radial marking over the full three-component period band -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

def Band (v : Spin) := 0 < horizontal v ∧ |v 2 / magnitude v| < 1/2
def scale (v : Spin) := Real.sqrt (magnitude v)

namespace Band
variable (h : Band v)
include h
theorem pos : 0 < magnitude v := ALE.regular.positive h.1
theorem scale_pos : 0 < scale v := Real.sqrt_pos.mpr h.pos
theorem sq : scale v ^ 2 = magnitude v := Real.sq_sqrt h.pos.le
theorem unit : Quaternion.normSq (lift v) = 1 := lift_unit h.1
theorem lower : -(1/2:ℝ) ≤ (lift v).re := lift_re_lower h.1 h.2.le
theorem smooth : ContDiffAt ℝ ∞ scale v :=
  (ALE.regular.area h.1).sqrt h.pos.ne'

theorem rescale (k : 0 < r) : Band (r • v) := by
  unfold Band
  rw [horizontal_scale v k,magnitude_scale v k,Pi.smul_apply,smul_eq_mul,
    mul_div_mul_left _ _ k.ne']
  exact ⟨mul_pos k h.1,h.2⟩

theorem nearby : ∀ᶠ w in 𝓝 v, Band w := by
  have e : Continuous horizontal := by unfold horizontal; fun_prop
  have f : Continuous magnitude := by unfold magnitude; fun_prop
  have c : ContinuousAt (fun w : Spin => |w 2 / magnitude w|) v :=
    ((continuous_apply (2:Fin 3)).continuousAt.div f.continuousAt h.pos.ne').abs
  exact (e.continuousAt.eventually (lt_mem_nhds h.1)).and
    (c.eventually (gt_mem_nhds h.2))

end Band

theorem scale_rescale (v : Spin) (h : 0 < r) : scale (r^2 • v) = r * scale v := by
  rw [scale,scale,magnitude_scale _ (by positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_sq h.le]

end Ricci5.Mark
