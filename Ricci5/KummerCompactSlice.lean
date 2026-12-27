import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Choose

/-! Derivatives in the second factor of a smooth family are jointly
smooth. Compactness of the two parameter sets then gives simultaneous
bounds, even if neither set has interior. -/
namespace Ricci5.Kummer.RealGeometry

variable {X E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : X × E → F}

theorem slice_iterated_smooth {p : X × E} (h : ContDiffAt ℝ (⊤ : ℕ∞) f p) (n : ℕ) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : X × E => iteratedFDeriv ℝ n (fun v => f (z.1,v)) z.2) p := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.contDiffAt.comp p h
  | succ n ih =>
    let g (z : X × E) := iteratedFDeriv ℝ n (fun v => f (z.1,v))
    have hg : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry g) (p,p.2) :=
      ih.comp (p,p.2) (f:=fun w : (X × E) × E => (w.1.1,w.2))
        ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have d : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : X × E => fderiv ℝ (g z) z.2) p :=
      hg.fderiv contDiffAt_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm.contDiff.contDiffAt.comp
      p (f:=fun z : X × E => fderiv ℝ (g z) z.2) d

theorem compact_slice_bounds {K : Set X} {U : Set E} (hK : IsCompact K) (hU : IsCompact U)
    (sm : ∀ p ∈ K ×ˢ U, ContDiffAt ℝ (⊤ : ℕ∞) f p) :
    ∃ M : ℕ → ℝ, (∀ n, 0 < M n) ∧ ∀ x ∈ K, ∀ u ∈ U,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun v => f (x,v)) u ∧
      ∀ n, ‖iteratedFDeriv ℝ n (fun v => f (x,v)) u‖ ≤ M n := by
  choose D bound using fun n => (hK.prod hU).exists_bound_of_continuousOn
    (f:=fun z : X × E => iteratedFDeriv ℝ n (fun v => f (z.1,v)) z.2)
    (fun z hz => (slice_iterated_smooth (sm z hz) n).continuousAt.continuousWithinAt)
  refine ⟨fun n => max 1 (D n),fun _ => zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx u hu
  refine ⟨?_,fun n => (bound n (x,u) ⟨hx,hu⟩).trans (le_max_right _ _)⟩
  exact (sm (x,u) ⟨hx,hu⟩).comp u (f:=fun v => (x,v)) (contDiffAt_const.prodMk contDiffAt_id)

end Ricci5.Kummer.RealGeometry
