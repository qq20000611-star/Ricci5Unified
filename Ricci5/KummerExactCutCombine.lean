import Ricci5.KummerExactCutMask

/-! # Composition rule for the signed annular feedback -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.ExactCut

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open CapTest Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

open ALE (Spin signedMass density)
variable {dz dt V₀ : ℝ} {uz ut dv v₀ : Spin}

theorem combined {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G H : α → ℝ}
    (i : Integrable F μ) (j : Integrable G μ) (k : Integrable H μ) :
    Integrable (fun y => blend (F y) (G y) (H y)) μ ∧
    (∫ y, blend (F y) (G y) (H y) ∂μ) = blend (∫ y, F y ∂μ) (∫ y, G y ∂μ) (∫ y, H y ∂μ) := by
  have c := i.div_const 3825
  have d := j.const_mul (-272/3825)
  have e := k.const_mul (4096/3825)
  refine ⟨(c.add d).add e,?_⟩
  unfold blend
  erw [integral_add (c.add d) e,integral_add c d,integral_div,integral_const_mul,integral_const_mul]

theorem mass_eq {f g h : ℝ → ℝ} (i : Integrable (tested a f w₀ H) (metricEndVolume a a))
    (j : Integrable (tested a g w₀ H) (metricEndVolume a a))
    (k : Integrable (tested a h w₀ H) (metricEndVolume a a)) :
    Integrable (tested a (fun r => blend (f r) (g r) (h r)) w₀ H) (metricEndVolume a a) ∧
    mass a (fun r => blend (f r) (g r) (h r)) w₀ H =
      blend (mass a f w₀ H) (mass a g w₀ H) (mass a h w₀ H) := by
  have e : tested a (fun r => blend (f r) (g r) (h r)) w₀ H =
      fun y => blend (tested a f w₀ H y) (tested a g w₀ H y) (tested a h w₀ H y) := by
    funext y
    unfold tested blend
    ring
  unfold mass
  rw [e]
  exact combined i j k

end Ricci5.ExactCut
