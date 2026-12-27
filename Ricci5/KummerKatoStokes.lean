import Ricci5.KummerKatoFlux

/-! # Stokes identity and integrability for bounded radial support -/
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

def density (V : VField) (y : EulerShell) := divergence 1 V (coords y)

theorem compact_stokes (b : NormalFlux 1 V) (d : ∀ y ∈ regularBox 1, VD V (coords y))
    (h : ∀ x, r < x 0 → V x = 0) :
    Integrable (density V) μ ∧ (∫ y, density V y ∂μ) = 0 := by
  let Z : ℕ → VField := fun n => times (radial (cut2 n)) V
  have z : ∀ n x, Z n x = cut2 n (x 0) • V x := fun _ _ => rfl
  have e (n) (y) (m : y ∈ regularBox 1) : VD (Z n) (coords y) :=
    times_diff (cut_differentiable n y) (d y m)
  obtain ⟨n,u⟩ := exists_nat_gt r
  have eq : Z n = V := by
    funext x
    rw [z]
    by_cases k : r < x 0
    · rw [h x k,smul_zero]
    have l : x 0 / ((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [cut2,cutoff_inner l,one_pow,one_smul]
  have i := cut_grad_mem one_pos z e b.represents b.diff n
  have t := b.box_of_cut z one_pos n
  rw [eq] at i t
  refine ⟨?_,integral_divergence one_pos d t i⟩
  have dm : Measurable (fun y => ENNReal.ofReal (boxDensity y)) := by unfold boxDensity; fun_prop
  rw [μ,box_eq one_pos]
  apply (integrable_withDensity_iff_integrable_smul' dm
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).2
  have s : IntegrableOn (fun y => ∑ k,boxGrad 1 V k y) (regularBox 1) :=
    integrable_finsetSum _ (fun k _ => i k)
  refine s.integrable.congr ?_
  filter_upwards [ae_restrict_mem (open_box 1).measurableSet] with y m
  simp only [ENNReal.toReal_ofReal (box_density_pos one_pos m).le,smul_eq_mul]
  exact (divergence_density one_pos (coords_chart m) (d y m)).symm

theorem Static.flow_int (b : Static H C) (p : 0 < ε) (n : ℕ) :
    Integrable (density (flow H ε n)) μ ∧ (∫ y, density (flow H ε n) y ∂μ) = 0 :=
  compact_stokes (normal_flow b.normal.some p n) (b.flow_diff p n) (r:=2*unit n)
    (fun _ h => flow_off H ε h)

end Ricci5.Kato
