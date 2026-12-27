import Ricci5.KummerUntwistCompact

/-! # Uniform bounds for all components of the pulled-back field -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Untwist

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder
open Twisted (Rotation wind unwind)
open BaseMetric (lateral height)
open Outer (off)
variable [FlatShape] {P : Rotation} {x y : E} {z : Y} {j : J} {r t M T : ℝ} {b : Bool}
  {U W : J → Field} {q : C2} {f : C2 → C2}

variable (h : Mark.Band P.1)
include h

theorem bound (j : J) : ∃ C ≥ 0, ∀ x H, |assign (jacobian P x) H j| ≤ C*‖H‖ := by
  obtain ⟨K,e,v⟩ := compact h
  have u : Continuous (fun z : End × Fibre => assign z.1 z.2 j) :=
    continuous_iff_continuousAt.mpr fun z => (smooth_assign _ _ _).continuousAt
  obtain ⟨C,b⟩ := (e.prod (isCompact_closedBall (0:Fibre) 1)).exists_bound_of_continuousOn
    u.continuousOn
  refine ⟨|C|,abs_nonneg _,fun x H => ?_⟩
  by_cases m : H = 0
  · simp [m]
  have k := norm_pos_iff.mpr m
  have s : ‖H‖⁻¹ • H ∈ Metric.closedBall (0:Fibre) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr k),inv_mul_cancel₀ k.ne']
  have g := b (jacobian P x,‖H‖⁻¹ • H) ⟨v x,s⟩
  rw [map_smul,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_pos
    (inv_pos.mpr k),inv_mul_le_iff₀ k,mul_comm] at g
  exact g.trans (mul_le_mul_of_nonneg_right (le_abs_self _) k.le)

end Ricci5.Untwist
