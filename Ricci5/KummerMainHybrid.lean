import Ricci5.KummerMainClosingEstimate
import Ricci5.KummerMainCutoffs

/-! # Choosing a single amplitude before the coupled nonlinear update -/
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

open Drift
variable {A C δ H : ℝ} {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [T2Space X] [LocallyConvexSpace ℝ X]

def outerRadius (l : ℝ) := l^((1:ℝ)/200)

theorem outer_zero : Tendsto outerRadius (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  unfold outerRadius
  simpa using t.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1/200))

structure Threshold (s : Setup) (C H δ l : ℝ) : Prop where
  cuts : s.Separated H l
  small : C*outerRadius l ≤ δ
  source : ∀ E ∈ s.ball l, ∀ f : Fn, s.Symmetric f → s.CapBound l E f C →
    ForcingBound s.slab s.pattern (s.extend f) (δ*l^2)

theorem threshold (s : Setup) (c : 0 ≤ C) (r : 1 ≤ H) (d : 0 < δ) :
    ∀ᶠ l in 𝓝[>] 0, s.Threshold C H δ l := by
  have k := outer_zero.const_mul C
  rw [mul_zero] at k
  filter_upwards [s.separates r,k.eventually (ge_mem_nhds d),s.forcing c d]
    with l j i g using ⟨j,i,g.2⟩

theorem Speed_mono {p : Params} {f : Fn} {M N : ℝ} (h : Speed p f M) (v : M ≤ N) :
    Speed p f N :=
  ⟨h.nn.trans v,h.odd,h.circ,h.bound.mono v,fun _ i _ j =>
    (h.lip _ i _ j).trans (mul_le_mul_of_nonneg_right v (close_dist _ _).nn)⟩

structure ProjectionData (s : Setup) (l C : ℝ) (E : Triple) (B : Fn) (F : Fin 3 → Fn) : Prop where
  speed : Speed s.slab B (C*outerRadius l)
  parity : ∀ i, s.Symmetric (F i)
  bound : ∀ i, s.CapBound l E (F i) C

def completeForce (s : Setup) (F : Fin 3 → Fn) := fun i => s.extend (F i)

theorem Threshold.closed (t : s.Threshold C H δ l) {E : Triple} (b : E ∈ s.ball l)
    {B : Fn} {F : Fin 3 → Fn} (x : s.ProjectionData l C E B F) :
    s.SourceData l δ B (s.completeForce F) :=
  ⟨Speed_mono x.speed t.small, fun i => t.source E b _ (x.parity i) (x.bound i)⟩

theorem hybrid {K : Set X} (t : s.Threshold C H δ l) (h : s.Admits A δ)
    (a : A ∈ Ioc (0:ℝ) s.width)
    (kc : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty)
    (T : s.states K l A → K) (ct : Continuous T)
    {B : s.states K l A → Fn} {F : s.states K l A → Fin 3 → Fn}
    (x : ∀ j, s.ProjectionData l C j.val.2 (B j) (F j))
    (cb : ∀ u ∈ s.domain, Continuous (fun j => B j u))
    (cf : ∀ i, ∀ u ∈ s.domain, Continuous (fun j => F j i u)) :
    ∃ j : s.states K l A, (T j).val = j.val.1 ∧
      s.PhaseEquation l j.val.2 j.val.2 (B j) (s.completeForce (F j)) := by
  have b (j : s.states K l A) : j.val.2 ∈ s.ball l :=
    s.sector_ball l (s.sector_mono (mul_le_mul_of_nonneg_right a.2 (sq_nonneg l)) j.property.2)
  exact coupled h a.1.le kc cv ne T ct (fun j => t.closed (b j) (x j))
    (fun u i d => cb u ⟨i.1,d⟩) (fun i => forcing_cont (cf i))

end Setup

end Ricci5.Kummer.Main
