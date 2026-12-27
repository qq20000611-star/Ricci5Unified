import Ricci5.KummerWorldNatural
import Ricci5.AtlasChange

/-! # A fixed smooth manifold representing the initial slice -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.World

open Motion LocalMetric HeatGauge
variable {X : Type*} [TopologicalSpace X] {t s u T : ℝ}
  {p q : ℝ × X} {z y : Z} {x w : Space5} {a b : X}

variable {A B C : Tile X} {U : Set ℝ} {F G : Map}

open Metric
variable {f g : ℝ → X} {L : Atlas X U} {I K : Set ℝ}

variable {D : Strip X U} {σ : Space5 → X} {P Q : Space5 → Space5}

open scoped Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space5 M] [IsManifold 𝓘(ℝ,Space5) ∞ M]

def root (θ : M → X) (p : M) : Space5 → X := θ ∘ (chartAt Space5 p).symm

structure Seed (D : Strip X U) (s : ℝ) (M : Type*) [TopologicalSpace M] [ChartedSpace Space5 M] where
  time : s ∈ U
  label : M ≃ X
  start : ∀ p x, x ∈ (chartAt Space5 p).target → Admits D s (root label p) x s

namespace Seed

variable [CompactSpace X] [T2Space X] (r : Seed D s M)

def view (p : M) := metric D s (root r.label p)

omit [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℝ,Space5) ∞ M] in
theorem ready (p : M) (m : x ∈ (chartAt Space5 p).target) :
    Ready D s (root r.label p) x :=
  Ready.of_open (chartAt Space5 p).open_target (r.start p) m

omit [IsManifold 𝓘(ℝ,Space5) ∞ M] in
theorem solution (p : M) (ht : t ∈ U) (m : x ∈ (chartAt Space5 p).target) :
    Solution (r.view p) (t,x) :=
  (r.ready p m).solution r.time ht

theorem compatible (ht : t ∈ U) (p q y : M) (a : y ∈ (chartAt Space5 p).source)
    (b : y ∈ (chartAt Space5 q).source) (i j : Index5) :
    r.view p t (chartAt Space5 p y) i j =
      ∑ k, ∑ l, partialDeriv (fun z => chartChange p q z k) i (chartAt Space5 p y) *
        r.view q t (chartAt Space5 q y) k l *
        partialDeriv (fun z => chartChange p q z l) j (chartAt Space5 p y) := by
  let P := chartAt Space5 p
  let Q := chartAt Space5 q
  have v : P y ∈ (P.symm.trans Q).source := ⟨P.map_source a,show P.symm (P y) ∈ Q.source by rwa [P.left_inv a]⟩
  have w := (P.symm.trans Q).open_source.mem_nhds v
  have e : chartChange p q (P y) = Q y := congrArg Q (P.left_inv a)
  have u : root r.label p =ᶠ[𝓝 (P y)] root r.label q ∘ chartChange p q := by
    filter_upwards [w] with z h
    exact congrArg r.label (Q.left_inv h.2).symm
  have l := (r.ready p (P.map_source a)).at_time r.time ht
  have k : Admits D s (root r.label q) (chartChange p q (P y)) t := by
    rw [e]; exact (r.ready q (Q.map_source b)).at_time r.time ht
  have h := natural l k (((chartChange_smooth p q).contDiffAt w).differentiableAt (by norm_num)) u
  rw [e] at h
  change r.view p t (P y) i j = _
  rw [view,h]
  simp only [Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  exact Finset.sum_comm

end Seed

end Ricci5.World
