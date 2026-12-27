import Ricci5.KummerALEDrift
import Ricci5.KummerALELeibniz

/-! # First material derivative of the metric in the fixed chart -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.PeriodForm OrthogonalSlice
local notation "∂" => LocalMetric.partialDeriv
variable {V Y : Space4 → Space4} {f g : Space4 → ℝ} {i j : Fin 4} {k : Fin 3}

variable {Q R : ℝ → Mat4} {C D L N : Mat4} {P G : Space4 → Mat4}

variable {B : ℝ → ℝ} {A : ℝ → Spin}

theorem E_diff (h : 0 < b) (x : Space4) : DMat (E b) x :=
  fun i j => (E_smooth h i j).differentiable (by simp) _

theorem frame_rate (k : HasDerivAt B d t) (h : 0 < B t) (p : x ∈ chart 0) (u : Spin) :
    Rate (fun y => E (B y) x)
      (drift (B t) (amp (B t) (x 0)) d u * E (B t) x +
        rows (E (B t)) (beta (B t) u) x) t :=
  fun _ _ => E_material_rate k h p u _ _

theorem fixed_const (C : Mat4) (V : Space4 → Space4) (x : Space4) :
    along (fun _ => C) V x = 0 := by
  ext i j
  simp [along,gradient,Matrix.sum_apply]

def mode (b : ℝ) (v : Spin) (x : Space4) := amp b (x 0) • tensor v
def TT (b : ℝ) (v : Spin) (x : Space4) := inBasis (E b x) (mode b v x)

theorem mode_eq (a : ℝ) (v : Spin) (x : Space4) :
    mode (a^2) v x = tensorMode a v ![rad (a^2) (x 0),x 1,x 2,x 3] := by
  rw [mode,tensor_eq]
  rfl

theorem metric_rate (k : HasDerivAt B d t) (h : 0 < B t) (p : x ∈ chart 0) (u : Spin) :
    Rate (fun y => sym (B y) x) (TT (B t) (velocity (B t) d u) x +
      lie (sym (B t)) (beta (B t) u) x) t := by
  let G : Space4 → Mat4 := fun _ => 1
  have g : DMat G x := fun _ _ => differentiableAt_const _
  have f : Rate (fun _ => (1:Mat4)) (0 + along G (beta (B t) u) x) t := by
    rw [fixed_const,add_zero]
    exact Rate.const _ _
  have e := moving_basis (E_diff h x) g (frame_rate k h p u) f rfl rfl
  simp only [G,inBasis,Matrix.mul_one,material,Matrix.one_mul,zero_add] at e
  unfold TT mode
  rw [←first (B t) (amp (B t) (x 0)) d u]
  exact e

end Ricci5.ALE
