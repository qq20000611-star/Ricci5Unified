import Ricci5.KummerALEMultiplier

/-! # Restriction to one regular Euler box for the five-dimensional equation -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.PeriodForm OrthogonalSlice

variable {V Y : Space4 → Space4} {f g : Space4 → ℝ} {i j : Fin 4} {k : Fin 3}

variable {Q R : ℝ → Mat4} {C D L N : Mat4} {P G : Space4 → Mat4}

variable {B : ℝ → ℝ} {A : ℝ → Spin}

open AngularForms.FrameJet
variable {f g : ℝ → ℝ} {U W : ℝ → Spin} {z : ℝ}

/-- Radial coordinate is the squared cone radius. The seam and the bolt
can be discarded for testing against smooth tensors. -/
def box := {x : Space4 | x ∈ chart 0 ∧ x 2 ∈ Ioo 0 (2*Real.pi) ∧ x 3 ∈ Ioo 0 (2*Real.pi)}
abbrev Patch := ↥box
abbrev Blocks := Mat4 × Space4 × ℝ

theorem box_mem (ha : 0 < a) {y : EulerShell} (h : y ∈ regularBox a) :
    fromEuler a (coords y) ∈ box :=
  ⟨from_mem ha (coords_chart h),h.2.2⟩

def tangential (H : Patch → Blocks) (x : Space4) := by
  classical
  exact if h : x ∈ box then (H ⟨x,h⟩).1 else 0

def multiplier (v u : Spin) (x : Patch) : Blocks := (inject v u x,0,0)

theorem multiplier_zero (v : Spin) : multiplier v 0 = 0 := by
  funext x
  rw [multiplier,inject_zero]
  rfl

theorem cone_le (w b : ℝ) : Real.sqrt w ≤ rad b w := by
  apply Real.sqrt_le_sqrt
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem multiplier_support (h : regular v) (x : Patch)
    (e : 6*radius v ≤ Real.sqrt (x.val 0)) : multiplier v u x = 0 := by
  rw [multiplier,inject_support h (e.trans (cone_le _ _))]
  rfl

theorem multiplier_ae (h : regular v) (u w : Spin) :
    (fun y => test (radius v) w (tangential (multiplier v u)) (coords y)) =ᵐ[
      metricEndVolume (radius v) (radius v)] fun y => test (radius v) w (inject v u) (coords y) := by
  have i : 0 < radius v := Real.sqrt_pos.mpr h.positive
  filter_upwards [ae_box i] with y p
  unfold test
  dsimp only
  rw [tangential,dite_eq_left (box_mem i p)]
  rfl

theorem testable_multiplier (h : regular v) (u : Spin) :
    Testable (radius v) (tangential (multiplier v u)) :=
  fun w => (inject_integrable h u w).congr (multiplier_ae h u w).symm

theorem box_project (h : regular v) (u : Spin) :
    project v (tangential (multiplier v u)) = u := by
  refine Eq.trans ?_ (project_inject h u)
  unfold project
  congr 1
  funext i
  exact congrArg (fun t => t / Real.pi^2) (integral_congr_ae (multiplier_ae h u (testAxis i)))

end Ricci5.ALE
