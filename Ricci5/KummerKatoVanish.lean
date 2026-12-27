import Ricci5.KummerKatoFinite

/-! # Removal of the entire critical boundary term by an arbitrarily small Young parameter -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm EguchiHanson.Link
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

theorem Static.energy_cost (p : Static H C) (b : ∀ t, |deriv cutoff t| ≤ M) (w : 0 < ε) :
    (∫ y, energy H y ∂μ) ≤ ε*(M^2*C)*(81*Real.pi^2) + ε := by
  let D := ε*(M^2*C)
  have d : 0 ≤ D := mul_nonneg w.le (mul_nonneg (sq_nonneg _) p.constant)
  let g := fun n y => bill H D n y + (16/ε)*(far n).indicator (energy H) y
  have k (n : ℕ) := (p.energy_int.indicator (far_meas n)).const_mul (16/ε)
  have v (n) : Integrable (g n) μ := (p.bill_int D n).add (k n)
  have q (n) : 0 ≤ᵐ[μ] g n := by
    filter_upwards [ae_box one_pos] with y h
    refine (p.improved h n w).trans (add_le_add_left ?_ _)
    exact add_le_add_right ((mul_le_mul_of_nonneg_left (p.shell h b n) w.le).trans_eq
      (mul_assoc _ _ _).symm) _
  have l : ∀ᵐ y ∂μ, ∀ᶠ n in atTop, energy H y ≤ g n y := by
    filter_upwards [ae_box one_pos] with y h
    filter_upwards [far_gone y] with n j
    unfold g bill
    rw [Set.indicator_of_notMem j,mul_zero,add_zero]
    exact (p.work_far h j).trans (le_add_of_nonneg_right (mul_nonneg d (shell_nonneg _ _)))
  apply (test_bound p.energy_meas (ae_of_all _ (energy_nn H)) v q l
    (add_nonneg (mul_nonneg d (by positivity)) w.le) _).2
  have r := (far_limit p.energy_int).const_mul (16/ε)
  rw [mul_zero] at r
  filter_upwards [r.eventually (gt_mem_nhds w)] with n h
  unfold g
  rw [integral_add (p.bill_int D n) (k n), integral_const_mul]
  exact add_le_add (p.bill_cost d n) (le_of_lt h)

theorem Static.energy_zero (p : Static H C) : energy H =ᵐ[μ] 0 := by
  obtain ⟨M,_,b⟩ := exists_derivative_bound
  apply (integral_eq_zero_iff_of_nonneg (energy_nn _) p.energy_int).mp
  refine le_antisymm ?_ (integral_nonneg (energy_nn _))
  have u : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have j := ((u.mul_const (M^2*C)).mul_const (81*Real.pi^2)).add u
  simp only [zero_mul,zero_add] at j
  exact ge_of_tendsto j ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).mono fun _ h => p.energy_cost b h)

theorem Static.div_zero (p : Static H C) (m : y ∈ regularBox 1) :
    delta 1 H (coords y) = 0 := by
  have e : (fun z => delta 1 H (coords z)) =ᵐ[volume.restrict (regularBox 1)] fun _ => 0 :=
    ae_regularBox one_pos le_rfl (p.energy_zero.mono fun _ h => dotProduct_self_eq_zero.mp h)
  have d : ContinuousOn (fun z => delta 1 H (coords z)) (regularBox 1) := by
    intro u h
    exact ((differentiableAt_pi.mpr (delta_diff one_pos (coords_chart h)
      (p.normal.some.tensor.c2 h))).continuousAt.comp coords_cont.continuousAt).continuousWithinAt
  exact Measure.eqOn_open_of_ae_eq e (open_box _) d continuousOn_const m

end Ricci5.Kato
