import Ricci5.KummerMainExtension

/-! # The physical cap estimate implies the full small forcing condition for all inputs -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

variable {f : Fn} {M C δ : ℝ}

structure Symmetric (s : Setup) (f : Fn) : Prop where
  circ : ∀ t ∈ Ico s.b s.p.T, Function.Periodic (fun x => f (t,x)) (2*Real.pi)
  even : ∀ u ∈ s.domain, f (flip u) = f u

theorem extend_symm (g : s.Weighted s.domain f M) (h : s.Symmetric f) :
    periodic s.slab (s.extend f) ∧ evenOn s.slab (s.extend f) := by
  constructor
  · intro t i x
    refine tendsto_nhds_unique_of_eventuallyEq
      (g.tendsto (u:=(t,x+2*Real.pi)) i) (g.tendsto (u:=(t,x)) i) ?_
    filter_upwards [early_mem (s:=s) (u:=(t,x)) i] with y k
    exact h.circ _ k x
  intro u i
  refine tendsto_nhds_unique_of_eventuallyEq (g.tendsto (u:=flip u) i) (g.tendsto i) ?_
  filter_upwards [early_mem i] with t k using h.even _ k

theorem forcing (s : Setup) (c : 0 ≤ C) (d : 0 < δ) :
    ∀ᶠ l in 𝓝[>] 0, s.Small l ∧
      ∀ E ∈ s.ball l, ∀ f : Fn, s.Symmetric f → s.CapBound l E f C →
      Drift.ForcingBound s.slab s.pattern (s.extend f) (δ*l^2) := by
  let ε := δ / (9*s.inflation)
  have a := s.inflation_pos
  have e : 0 < ε := by unfold ε; positivity
  filter_upwards [s.period_small c e] with l h
  refine ⟨h.1,fun E b f i w => ?_⟩
  have g := (to_close (M:=ε*l^2) h.1 b h.2 w).weighted h.1 b (by positivity)
  have t := extend_symm g i
  refine (g.extend_bound.full (by positivity) t.1 t.2).mono (le_of_eq ?_)
  unfold ε
  field_simp

theorem forcing_cont {Λ : Type*} [TopologicalSpace Λ] {F : Λ → Fn}
    (h : ∀ u ∈ s.domain, Continuous (fun x => F x u)) :
    Drift.OnOpen s.slab (fun x => s.extend (F x)) := by
  intro u i t
  have b : u ∈ s.domain := ⟨i.1,t⟩
  exact (h _ b).congr fun x => (s.extend_eq _ b).symm

end Setup

end Ricci5.Kummer.Main
