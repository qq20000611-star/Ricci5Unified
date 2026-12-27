import Ricci5.KummerKatoTilt

/-! # Vanishing of the angular defect on every regular chart -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest
variable {u v : ℝ → ℝ}

theorem Static.bal_int (p : Static H C) (b : Control M) (n : ℕ) :
    Integrable (balance H C M n) μ ∧
      (∫ y, balance H C M n y ∂μ) ≤ charge C M n * (81*Real.pi^2) := by
  have h := p.flow_int (reg_pos n) n
  have i := (shell_small n).1.const_mul (charge C M n)
  refine ⟨h.1.add i,?_⟩
  unfold balance
  rw [integral_add h.1 i,h.2,zero_add,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (shell_small _).2 (charge_pos p.constant b.1 _)

theorem Static.tilt_zero (p : Static H C) : tilt H =ᵐ[μ] 0 := by
  obtain ⟨M,b⟩ : ∃ M, Control M := derivatives_bounded
  have d : AEStronglyMeasurable (tilt H) μ := by
    rw [μ,box_eq one_pos]
    exact (p.tilt_cont.aestronglyMeasurable (μ:=volume) (open_box _).measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have u (ε : ℝ) (e : 0 < ε) : Integrable (tilt H) μ ∧ (∫ y, tilt H y ∂μ) ≤ ε := by
    refine test_bound d (ae_of_all _ (tilt_nonneg H)) (fun n => (p.bal_int b n).1)
      (p.bal_nonneg b) (p.bal_limit b) e.le ?_
    have h := (charge_zero C M).mul_const (81*Real.pi^2)
    rw [zero_mul] at h
    filter_upwards [h.eventually (gt_mem_nhds e)] with n j
    exact (p.bal_int b n).2.trans j.le
  apply (integral_eq_zero_iff_of_nonneg (tilt_nonneg _) (u _ one_pos).1).mp
  refine le_antisymm ?_ (integral_nonneg (tilt_nonneg _))
  exact le_of_forall_pos_le_add fun ε e => by simpa only [zero_add] using (u ε e).2

theorem Static.direction (p : Static H C) (m : y ∈ regularBox 1) :
    H (coords y) = H (coords y) 3 0 • generator 2 := by
  have e : tilt H =ᵐ[volume.restrict (regularBox 1)] fun _ => 0 :=
    ae_regularBox one_pos le_rfl p.tilt_zero
  have d : tilt H y = 0 := Measure.eqOn_open_of_ae_eq e (open_box _) p.tilt_cont continuousOn_const m
  apply gap_zero (p.left y m).self_of_nhds
  have h : 0 < y.1 := zero_lt_one.trans m.1
  have w := value_pos one_pos H (coords y)
  unfold tilt at d
  field_simp at d
  linarith only [d]

end Ricci5.Kato
