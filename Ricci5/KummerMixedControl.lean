import Ricci5.KummerDirectionalProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Ordered parameter derivatives with spatial Hölder bounds. All
derivatives are taken at a fixed parameter. The spatial germ in the
smoothness condition permits sets with boundary. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Spatial
open Schauder
local notation "∞" => (⊤ : ℕ∞)
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S T : Set E} {α A B : ℝ} {u : X} {f g : E → X → Y} {k n : ℕ}

def pd (d : X) (f : E → X → Y) (x : E) (p : X) := fderiv ℝ (f x) p d

def ParamSmooth (S : Set E) (u : X) (f : E → X → Y) : Prop :=
  ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (f y) u

theorem ParamSmooth.pd (h : ParamSmooth S u f) (d : X) :
    ParamSmooth S u (Spatial.pd d f) := by
  intro x hx
  filter_upwards [h x hx] with y hy
  exact (hy.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

def Mixed (S : Set E) (α : ℝ) (k : ℕ) (u : X) : ℕ → (E → X → Y) → ℝ → Prop
  | 0, f, A => ParamSmooth S u f ∧ Control S α k (fun x => f x u) A
  | n+1, f, A => ParamSmooth S u f ∧ Control S α k (fun x => f x u) A ∧
      ∀ d : X, ‖d‖ ≤ 1 → Mixed S α k u n (pd d f) A

theorem Mixed.smooth (h : Mixed S α k u n f A) : ParamSmooth S u f := by
  cases n <;> rw [Mixed] at h <;> exact h.1

theorem Mixed.base (h : Mixed S α k u n f A) : Control S α k (fun x => f x u) A := by
  cases n with
  | zero => rw [Mixed] at h; exact h.2
  | succ m => rw [Mixed] at h; exact h.2.1

theorem Mixed.step (h : Mixed S α k u (n+1) f A) {d : X} (hd : ‖d‖ ≤ 1) :
    Mixed S α k u n (pd d f) A := by
  rw [Mixed] at h
  exact h.2.2 d hd

theorem Mixed.drop (h : Mixed S α k u (n+1) f A) : Mixed S α k u n f A := by
  induction n generalizing f with
  | zero => exact ⟨h.smooth,h.base⟩
  | succ m ih => exact ⟨h.smooth,h.base,fun _ hd => ih (h.step hd)⟩

theorem Mixed.mono (h : Mixed S α k u n f A) (sub : T ⊆ S) (le : A ≤ B) :
    Mixed T α k u n f B := by
  have sm : ParamSmooth T u f := fun x hx => h.smooth x (sub hx)
  induction n generalizing f with
  | zero => exact ⟨sm,h.base.mono sub le⟩
  | succ m ih => exact ⟨sm,h.base.mono sub le,fun d hd => ih (h.step hd) (sm.pd d)⟩

theorem Mixed.congr (h : Mixed S α k u n f A)
    (eq : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, g y =ᶠ[𝓝 u] f y) :
    Mixed S α k u n g A := by
  induction n generalizing f g with
  | zero =>
    refine ⟨?_,h.base.congr (fun x hx => (eq x hx).mono fun y hy => hy.eq_of_nhds)⟩
    intro x hx
    filter_upwards [h.smooth x hx,eq x hx] with y hy e
    exact hy.congr_of_eventuallyEq e
  | succ m ih =>
    refine ⟨?_,h.base.congr (fun x hx => (eq x hx).mono fun y hy => hy.eq_of_nhds),?_⟩
    · intro x hx
      filter_upwards [h.smooth x hx,eq x hx] with y hy e
      exact hy.congr_of_eventuallyEq e
    · intro d hd
      apply ih (h.step hd)
      intro x hx
      filter_upwards [eq x hx] with y e
      exact e.fderiv.mono fun _ a => DFunLike.congr_fun a d

theorem Mixed.eval (h : Mixed S α k u n f A) (d : Fin n → X) (hd : ∀ i, ‖d i‖ ≤ 1) :
    Control S α k (fun x => iteratedFDeriv ℝ n (f x) u d) A := by
  induction n generalizing f with
  | zero => simpa using h.base
  | succ m ih =>
    apply (ih (h.step (hd (Fin.last m))) (Fin.init d) (fun i => hd i.castSucc)).congr
    intro x hx
    filter_upwards [h.smooth x hx] with y hy
    let ev : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y (d (Fin.last m))
    have sm : ContDiffAt ℝ ∞ (fderiv ℝ (f y)) u := hy.fderiv_right (by simp)
    change iteratedFDeriv ℝ (m+1) (f y) u d =
      iteratedFDeriv ℝ m (ev ∘ fderiv ℝ (f y)) u (Fin.init d)
    rw [ev.iteratedFDeriv_comp_left sm (by simp),iteratedFDeriv_succ_apply_right]
    rfl

end Ricci5.Kummer.Spatial
