import Ricci5.KummerChannelProbe

/-! # Finite maximal time and bounded scalar curvature from the raw patch estimates -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.Channel

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

open Matrix
variable {a b c : Law} {θ : Ix → Field}

open LocalCoords
variable {m n : Ix → Ix → Field}

open Motion LocalMetric
variable {p : Motion.Z}

variable {X : Type*} [TopologicalSpace X] {U₀ : Set ℝ} {w : ℝ × X}

variable {A B : Patch X} {l : A.Chart T α} {d : B.Chart T α}

open Intrinsic
variable {r : RawAtlas X T α (Ioo 0 T)} {L : Motion.Family} {u : ℝ → Space5}
  {δ₀ : ℝ → ℝ} {P : ℝ × X → ℝ}

def Window (r : RawAtlas X T α (Ioo 0 T)) (L : Motion.Family) (u : ℝ → Space5) :=
  ∀ᶠ t in 𝓝[<] T, ∃ A ∈ r.patches, pack (t,u t) ∈ A.map.target ∧
    L t =ᶠ[𝓝 (u t)] HeatGauge.field A.law.m t

theorem Window.meets (d : Window r L u) : ∀ᶠ t in 𝓝[<] T, Meets r L u t := by
  filter_upwards [d] with t h
  obtain ⟨A,m,k,b⟩ := h
  obtain ⟨l,v⟩ := r.solve _ m _ k
  have e := l.low (p:=(t,u t)) v
  let F := sl (coordinates l.φ) t
  have a : (t,F (u t)) ∈ (A.tile l).target := l.sheet.forward v
  refine ⟨A.tile l,⟨A,m,l,rfl⟩,F,a,?_,e.target,e.smooth,b.trans e.metric⟩
  filter_upwards [b,e.positive] with x h p
  rwa [h]

theorem Window.escape (d : Window r L u) (e : Bounds T L u δ₀)
    (h : ∀ᶠ t in 𝓝[<] T, Tangential (L t) (u t 0) (tailCov (u t))) :
    World.Escape r.atlas T := from_bounds e d.meets h

open scoped Manifold
variable [CompactSpace X] [T2Space X] [ChartedSpace Space5 X] [IsManifold 𝓘(ℝ,Space5) ∞ X]

theorem endpoint (k : s ∈ Ioo 0 T) (m : Marked r s)
    (b : Potential r P C K) (d : Window r L u) (e : Bounds T L u δ₀)
    (h : ∀ᶠ t in 𝓝[<] T, Tangential (L t) (u t 0) (tailCov (u t))) :
    FiniteMaximalBoundedScalarOn X := b.shield.endpoint m.label k (d.escape e h)

end Ricci5.Channel
