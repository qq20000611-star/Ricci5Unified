import Ricci5.KummerALEMoment

/-! # Integrated baseline cancellation for the actual cap and both shift fields -/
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

theorem cancellation (ha : 0 < a) {H : ℝ → ℝ} {y : Spin}
    (q : ∀ᶠ j in 𝓝 z, HasDerivAt B (f j) j)
    (l : SpinRate (direction B f U) y z) (k : HasDerivAt H d t)
    (e : H t = B z) (h : B z = a^2) (V : ℝ) (W : ℝ → Spin) (v : Spin) :
    moment a v (horizontalTerm B U H W V z t) =
      Real.pi^2 * (v ⬝ᵥ forcing (a^2) (f z) d V (U z) (W t) y) := by
  refine (moment_eq (M:=residual a (f z) d V (U z) (W t) y) ha ?_).trans (density_total ha)
  intro x p
  have hp : 0 < B z := h.symm ▸ sq_pos_of_pos ha
  rw [horizontal_eq q l k e hp p V,h]
  rfl

theorem mode_properties (ha : 0 < a) (p : x ∈ chart a) (v : Spin) :
    let M := fun y : Space4 => mode (a^2) v (fromEuler a y)
    M x = tensorMode a v x ∧ (M x)ᵀ = M x ∧ (M x).trace = 0 ∧
      frameDivergence a (tensorMode a v) x = 0 ∧
      tensorLichnerowicz a (tensorMode a v) x = 0 := by
  have e : mode (a^2) v (fromEuler a x) = tensorMode a v x := by
    rw [mode_eq]
    exact congrArg (tensorMode a v) (to_from ha p)
  simp only [e]
  exact ⟨trivial,(tensorMode_symmetric_tracefree _ _ _).1,(tensorMode_symmetric_tracefree _ _ _).2,
    tensorMode_divergence_free ha p _,tensorMode_kernel ha p _⟩

end Ricci5.ALE
