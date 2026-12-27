import Ricci5.KummerSpatialHolder
import Ricci5.KummerSchauderKernel

/-! Uniform bounds for ordered spatial derivatives along unit vectors.
At each order the same constant includes the sup norm and oscillation.
The set need not be open. Derivatives are those of the total function. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Spatial
open Schauder
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S T : Set E} {f g : E → Y} {α A B : ℝ} {k : ℕ}

def dir (v : E) (f : E → Y) (x : E) := fderiv ℝ f x v

structure Osc (S : Set E) (α : ℝ) (f : E → Y) (A : ℝ) : Prop where
  nn : 0 ≤ A
  val : ∀ x ∈ S, ‖f x‖ ≤ A
  osc : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ A * dist x y ^ α

def Control (S : Set E) (α : ℝ) : ℕ → (E → Y) → ℝ → Prop
  | 0, f, A => Osc S α f A
  | n+1, f, A => Osc S α f A ∧ (∀ x ∈ S, ContDiffAt ℝ 1 f x) ∧
      ∀ v : E, ‖v‖ ≤ 1 → Control S α n (dir v f) A

theorem Control.base (h : Control S α k f A) : Osc S α f A := by
  cases k with
  | zero => exact h
  | succ n => exact (show Osc S α f A ∧ _ from h).1

theorem Control.diff (h : Control S α (k+1) f A) (x : E) (hx : x ∈ S) :
    ContDiffAt ℝ 1 f x := by
  rw [Control] at h
  exact h.2.1 x hx

theorem Control.step (h : Control S α (k+1) f A) {v : E} (hv : ‖v‖ ≤ 1) :
    Control S α k (dir v f) A := by
  rw [Control] at h
  exact h.2.2 v hv

theorem Control.drop (h : Control S α (k+1) f A) : Control S α k f A := by
  induction k generalizing f with
  | zero => exact h.base
  | succ n ih =>
    rw [Control]
    exact ⟨h.base,h.diff,fun _ hv => ih (h.step hv)⟩

omit [NormedSpace ℝ Y] in
theorem Osc.mono (h : Osc S α f A) (sub : T ⊆ S) (le : A ≤ B) : Osc T α f B :=
  ⟨h.nn.trans le,fun x hx => (h.val x (sub hx)).trans le,
    fun x hx y hy => (h.osc x (sub hx) y (sub hy)).trans
      (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg dist_nonneg _))⟩

theorem Control.mono (h : Control S α k f A) (sub : T ⊆ S) (le : A ≤ B) :
    Control T α k f B := by
  induction k generalizing f with
  | zero => exact h.base.mono sub le
  | succ n ih =>
    rw [Control]
    exact ⟨h.base.mono sub le,fun x hx => h.diff x (sub hx),fun _ hv => ih (h.step hv)⟩

theorem Control.congr (h : Control S α k f A) (eq : ∀ x ∈ S, g =ᶠ[𝓝 x] f) :
    Control S α k g A := by
  induction k generalizing f g with
  | zero =>
    refine ⟨h.base.nn,fun x hx => ?_,fun x hx y hy => ?_⟩
    · rw [(eq x hx).eq_of_nhds]
      exact h.base.val x hx
    · rw [(eq x hx).eq_of_nhds,(eq y hy).eq_of_nhds]
      exact h.base.osc x hx y hy
  | succ n ih =>
    rw [Control]
    refine ⟨?_,fun x hx => (h.diff x hx).congr_of_eventuallyEq (eq x hx),?_⟩
    · refine ⟨h.base.nn,fun x hx => ?_,fun x hx y hy => ?_⟩
      · rw [(eq x hx).eq_of_nhds]
        exact h.base.val x hx
      · rw [(eq x hx).eq_of_nhds,(eq y hy).eq_of_nhds]
        exact h.base.osc x hx y hy
    · intro v hv
      exact ih (h.step hv) fun x hx => (eq x hx).fderiv.mono fun _ e => DFunLike.congr_fun e v

theorem Control.derivative {o : E} {R : ℝ} (h : Control (closedBall o R) α (k+1) f A) :
    DerivativeBound f o R α A := by
  refine ⟨h.base.nn,fun x hx => (h.diff x hx).differentiableAt one_ne_zero,?_,?_⟩
  · intro x hx
    exact ContinuousLinearMap.opNorm_le_of_unit_norm h.base.nn
      (fun _ hv => (h.step hv.le).base.val x hx)
  · intro x hx y hy
    exact ContinuousLinearMap.opNorm_le_of_unit_norm
      (mul_nonneg h.base.nn (Real.rpow_nonneg dist_nonneg _))
      (fun _ hv => (h.step hv.le).base.osc x hx y hy)

end Ricci5.Kummer.Spatial
