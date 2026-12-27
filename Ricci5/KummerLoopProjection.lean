import Ricci5.KummerLoopPeriods
import Ricci5.KummerMainCompensated

/-! # A fixed point with all three physical forces in the moving cap norm -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Loop

open Coupling
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [T2Space X] {K : Set X}

open Kummer Kummer.Main Kummer.Terminal Main.Setup
variable {s : Setup} {A δ l C : ℝ}

theorem coupled (h : s.Admits A δ) (a : A ∈ Ioc (0:ℝ) s.width)
    (kc : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty)
    {P : s.states K l A → X → Prop} (d : Detects (fun x y : s.states K l A => P x y.val.1))
    (solve : ∀ x, ∃ y ∈ K, P x y)
    {F : s.states K l A → Fin 3 → Fn}
    (small : ∀ E ∈ s.ball l, ∀ f : Fn, s.Symmetric f → s.CapBound l E f C →
      Drift.ForcingBound s.slab s.pattern (s.extend f) (δ*l^2))
    (even : ∀ j i, s.Symmetric (F j i))
    (bound : ∀ j i, s.CapBound l j.val.2 (F j i) C)
    (cf : ∀ i, ∀ u ∈ s.domain, Continuous (fun j => F j i u)) :
    ∃ x : s.states K l A, P x x.val.1 ∧
      s.PhaseEquation l x.val.2 x.val.2 0 (s.completeForce (F x)) := by
  have b (j : s.states K l A) : j.val.2 ∈ s.ball l :=
    s.sector_ball l (s.sector_mono (mul_le_mul_of_nonneg_right a.2 (sq_nonneg l)) j.property.2)
  exact combined h a.1.le kc cv ne d solve
    (fun j => ⟨stopped_drift h.pos.le,fun i => small _ (b j) _ (even j i) (bound j i)⟩)
    (fun i => forcing_cont (cf i))

end Ricci5.Loop
