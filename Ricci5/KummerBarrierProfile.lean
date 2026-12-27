import Ricci5.EguchiHansonExhaustion

/-! # Second time jet of the fourth root up to the zero section -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Barrier

open Ricci5.Kummer Ricci5.Kummer.CanonicalForm Ricci5.Kummer.CapMetric
open Ricci5.Kummer.EHMaximum Ricci5.Kummer.CapMetric.LineJet
variable {a b x y s : ℝ} {p v : C2}

def root (s : ℝ) := Real.sqrt (Real.sqrt s)

theorem root_pos (h : 0 < s) : 0 < root s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h)
theorem root_sq (s : ℝ) : root s ^ 2 = Real.sqrt s := Real.sq_sqrt (Real.sqrt_nonneg s)

theorem root_fourth (h : 0 ≤ s) : root s ^ 4 = s := by
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,root_sq,Real.sq_sqrt h]

theorem root_d (h : 0 < s) : HasDerivAt root (1/(4*root s^3)) s := by
  have p := Real.sqrt_pos.mpr h
  have z := root_pos h
  have d := (Real.hasDerivAt_sqrt p.ne').comp s (Real.hasDerivAt_sqrt h.ne')
  change HasDerivAt root _ _ at d
  convert d using 1
  change 1/(4*root s^3) = 1/(2*root s)*(1/(2*Real.sqrt s))
  rw [← root_sq]
  field_simp
  ring

theorem root_jet (h : 0 < s) : HasJet root s (1/(4*root s^3)) (-3/(16*root s^7)) := by
  have z := root_pos h
  refine ⟨fun t => 1/(4*root t^3), (lt_mem_nhds h).mono fun _ i => root_d i,rfl,?_⟩
  convert (hasDerivAt_const s (1:ℝ)).div (((root_d h).pow 3).const_mul 4) (by simp only [Pi.pow_apply]; positivity) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem translated [FlatShape] (a : ℝ) {x : ℝ} (h : 0 < a^4+x) :
    HasJet (fun t => root (a^4+t)) x (1/(4*root (a^4+x)^3)) (-3/(16*root (a^4+x)^7)) := by
  simpa only [id_eq,zero_add,one_pow,mul_one,mul_zero,add_zero] using
    (root_jet (s:=(fun t => a^4+id t) x) h).comp ((constant (a^4) x).add (identity x))

end Ricci5.Barrier
