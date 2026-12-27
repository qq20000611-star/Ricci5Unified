import Ricci5.KummerB4Background
import Ricci5.KummerB4SmoothVelocity
import Ricci5.KummerB4SmoothOperators
import Ricci5.KummerB4SmoothSplit
import Ricci5.KummerB4HigherBounds

/-! # Smoothness of base data and the full linear action -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Base_shift {p₁ : U → Base X}
    (sp₁ : ContDiff ℝ n p₁) :
    ContDiff ℝ n (fun p => Base.shift (p₁ p)) := by
  unfold Base.shift; fun_prop

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Base_metric {p₁ : U → Base X}
    (sp₁ : ContDiff ℝ n p₁) :
    ContDiff ℝ n (fun p => Base.metric (p₁ p)) := by
  unfold Base.metric; fun_prop

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Base_sharp {p₁ : U → Base X}
    (sp₁ : ContDiff ℝ n p₁) :
    ContDiff ℝ n (fun p => Base.sharp (p₁ p)) := by
  unfold Base.sharp; fun_prop

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Base_speed {p₁ : U → Base X}
    (sp₁ : ContDiff ℝ n p₁) :
    ContDiff ℝ n (fun p => Base.speed (p₁ p)) := by
  unfold Base.speed; fun_prop

omit [FiniteDimensional ℝ X] in
@[fun_prop] theorem smooth_Base_drift {p₁ : U → Base X}
    (sp₁ : ContDiff ℝ n p₁) :
    ContDiff ℝ n (fun p => Base.drift (p₁ p)) := by
  unfold Base.drift; fun_prop

@[fun_prop] theorem smooth_Base_material {h : U → Jet (Space X)} {M : U → Form (Space X)} {x : U → Space X}
    {y : U → Space X} {D : U → Drift X} {b : U → Shift X}
    (sh : ContDiff ℝ n h) (sM : ContDiff ℝ n M) (sx : ContDiff ℝ n x)
    (sy : ContDiff ℝ n y) (sD : ContDiff ℝ n D) (sb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun p => Base.material (h p) (M p) (x p) (y p) (D p) (b p)) := by
  unfold Base.material lie; fun_prop

@[fun_prop] theorem smooth_Base_coeff {p₁ : U → Base X} {h : U → Jet (Space X)} {r : U → Sharp (Space X)}
    (sp₁ : ContDiff ℝ n p₁) (sh : ContDiff ℝ n h) (sr : ContDiff ℝ n r) :
    ContDiff ℝ n (fun p => Base.coeff (p₁ p) (h p) (r p)) := by
  unfold Base.coeff; fun_prop

@[fun_prop] theorem smooth_Base_action (a : Frame (Space X) ι) {x : U → Space X} {y : U → Space X} {p₁ : U → Base X}
    {v₁ : U → ChangeField X}
    (sx : ContDiff ℝ n x) (sy : ContDiff ℝ n y) (sp₁ : ContDiff ℝ n p₁)
    (sv₁ : ContDiff ℝ n v₁) :
    ContDiff ℝ n (fun p => Base.action a (x p) (y p) (p₁ p) (v₁ p)) := by
  unfold Base.action; fun_prop

end Ricci5.Kummer.Residual
