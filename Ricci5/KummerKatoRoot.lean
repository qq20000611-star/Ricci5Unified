import Ricci5.KummerKatoProduct

/-! # Regularization of the fourth root of the squared section norm -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

def root (u : ℝ) := Real.sqrt (Real.sqrt u)
def slope (u : ℝ) := 1 / (2 * root u ^ 3)
def weight (H : FrameJet.Field) (ε : ℝ) (x : Space4) := sizeSq H x + ε
def value (H : FrameJet.Field) (ε : ℝ) := root ∘ weight H ε
def velocity (H : FrameJet.Field) (ε : ℝ) := times (slope ∘ weight H ε) (variation 1 H)

theorem root_pos (h : 0 < a) : 0 < root a :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h)

theorem root_four (h : 0 ≤ a) : root a ^ 4 = a := by
  rw [show 4 = 2*2 from rfl,pow_mul,root,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt h]

theorem root_deriv (h : 0 < a) : HasDerivAt root (1/(4*root a^3)) a := by
  have b := root_pos h
  have k := (Real.hasDerivAt_sqrt h.ne').sqrt (Real.sqrt_pos.mpr h).ne'
  refine k.congr_deriv ?_
  change 1/(2*Real.sqrt a)/(2*root a) = _
  rw [show Real.sqrt a = root a ^ 2 from (Real.sq_sqrt (Real.sqrt_nonneg a)).symm]
  field_simp
  norm_num

theorem slope_deriv (h : 0 < a) : HasDerivAt slope (-(3/(8*root a^7))) a := by
  have b := root_pos h
  refine ((hasDerivAt_const a (1:ℝ)).div (((root_deriv h).pow 3).const_mul 2)
    (by change (2:ℝ) * root a ^ 3 ≠ 0; positivity)).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem weight_pos (p : 0 < ε) (H : FrameJet.Field) (x : Space4) : 0 < weight H ε x :=
  add_pos_of_nonneg_of_pos (size_nonneg _ _) p

theorem value_pos (p : 0 < ε) (H : FrameJet.Field) (x : Space4) : 0 < value H ε x :=
  root_pos (weight_pos p _ _)

theorem weight_diff (h : FD H x) (ε : ℝ) : DifferentiableAt ℝ (weight H ε) x :=
  (contract_diff h h).add_const ε

theorem weight_rule (h : FD H x) (ε : ℝ) (i : Fin 4) :
    dir 1 i (weight H ε) x = 2 * variation 1 H x i := by
  rw [← size_rule _ h,dir,dir]
  exact congrArg (fun v : Space4 →L[ℝ] ℝ => v (frameDirection 1 x i))
    (((contract_diff h h).hasFDerivAt.add_const ε).fderiv)

end Ricci5.Kato
