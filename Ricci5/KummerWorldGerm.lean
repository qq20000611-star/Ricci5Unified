import Ricci5.KummerWorldValue

/-! # Joint spacetime representation of the transported metric around every point -/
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

theorem Represents.by_germ (h : Admits D s σ x t) (m : A ∈ D.tiles)
    (r : ∀ᶠ y in 𝓝 x, (t,P y) ∈ A.target ∧ (t,D.go s t (σ y)) = A.point (t,P y)) :
    metric D s σ t x = induced P A t x := by
  have a := r.self_of_nhds
  obtain ⟨B,Q,q⟩ := h
  have j : (t,D.go s t (σ x)) ∈ A.source := by rw [a.2]; exact A.reads a.1
  have b := q.change m j
  have f : sl (B.trans A) t ∘ Q =ᶠ[𝓝 x] P := by
    filter_upwards [b.germ,r] with y u v
    have e := congrArg A.chart (u.2.symm.trans v.2)
    rw [A.self u.1,A.self v.1] at e
    exact congrArg Prod.snd e
  rw [b.value]
  let R := sl (B.trans A) t ∘ Q
  change (jac R x)ᵀ * A.metric t (R x) * jac R x = _
  rw [jac_near f,show R x = P x from f.eq_of_nhds]
  rfl

variable [CompactSpace X] [T2Space X]

def Ready (D : Strip X U) (s : ℝ) (σ : Space5 → X) (x : Space5) :=
  ∀ᶠ y in 𝓝 x, Admits D s σ y s

theorem Represents.near (r : Represents D s σ x t A P) (hs : s ∈ U) (ht : t ∈ U)
    (h : Ready D s σ x) :
    (fun y : Z => metric D s σ y.1 y.2) =ᶠ[𝓝 (t,x)] (fun y => induced P A y.1 y.2) := by
  filter_upwards [prod_mem_nhds (D.openSet.mem_nhds ht) h,
    eventually_eventually_nhds.mpr (r.joint hs ht)] with z v w
  have c : ContinuousAt (fun y => (z.1,y)) z.2 := by fun_prop
  exact by_germ (v.2.propagate hs v.1) r.member (c.eventually w)

theorem Represents.coordinate (r : Represents D s σ x t A P) (hs : s ∈ U) (ht : t ∈ U)
    (h : Ready D s σ x) : MetricChangeAt (metric D s σ t) (A.metric t) P x := by
  have a : RegularAt (A.metric t) (P x) := by
    have c : ContDiffAt ℝ ∞ (fun y => (t,y)) (P x) := by fun_prop
    have w := c.continuousAt.eventually (A.openT.mem_nhds r.here)
    exact ⟨w.mono fun y l => (D.solves _ r.member _ l).positive,fun i j =>
      (((D.solves _ r.member _ r.here).smooth i j).comp _ c).of_le (by simp)⟩
  have u := Intrinsic.pull_change (P:=P) (h:=A.metric t) (x:=x)
    (r.smooth.of_le (by simp)) a r.unit
  have c : ContinuousAt (fun y => (t,y)) x := by fun_prop
  have e : metric D s σ t =ᶠ[𝓝 x] Intrinsic.pull (A.metric t) P :=
    c.eventually (r.near hs ht h)
  refine ⟨⟨?_,fun i j => ?_⟩,a,u.smooth,e⟩
  · filter_upwards [u.source.positive,e] with y l w
    rwa [w]
  · exact (u.source.smooth i j).congr_of_eventuallyEq
      (e.mono fun _ w => congrArg (fun M : MetricMatrix => M i j) w)

end Ricci5.World
