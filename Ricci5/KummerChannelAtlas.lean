import Ricci5.KummerChannelTile

/-! # A compatible family of raw patches induces a heat atlas -/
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

structure RawAtlas (X : Type*) [TopologicalSpace X] (T α : ℝ) (U₀ : Set ℝ) where
  patches : Set (Patch X)
  cover : ∀ w : ℝ × X, w.1 ∈ U₀ → ∃ A ∈ patches, w ∈ A.map.source
  solve : ∀ A ∈ patches, Solved T α A.law A.map.target
  compatibility : ∀ A ∈ patches, ∀ B ∈ patches, ∀ z ∈ A.map.target, A.map.symm z ∈ B.map.source →
    Morph T α A.law B.law (A.change B) z

namespace RawAtlas
variable (r : RawAtlas X T α U₀)

theorem compatible (a : A ∈ r.patches) (b : B ∈ r.patches)
    (h : p ∈ (A.tile l).target) (v : (A.tile l).point p ∈ (B.tile d).source) :
    Motion.HeatChange ((A.tile l).trans (B.tile d)) (A.tile l).metric (B.tile d).metric p := by
  have u : pack p ∈ l.R := h
  have e : A.map.symm (moveTo l.ψ (pack p)) ∈ B.active d := by
    rw [← A.read_eq]; exact v
  have w : moveTo (A.change B) (moveTo l.ψ (pack p)) ∈ d.S := by
    rw [A.change_eq]
    exact e.2
  rw [Patch.trans_eq]
  refine transition l.classical d.classical u (d.sheet.forward w) ?_
  have o : ContinuousAt (A.map.symm ∘ moveTo l.ψ) (pack p) :=
    (A.map.symm.continuousAt (l.patch (l.sheet.backward u))).comp (l.sheet.back u).c.continuousAt
  filter_upwards [l.sheet.target.openSet.eventually_mem u,
    o.eventually ((B.op d).eventually_mem e)] with y j k
  have q := r.compatibility A a B b _ (l.patch (l.sheet.backward j)) k.1
  have s : moveTo (A.change B) (moveTo l.ψ y) ∈ d.S := by rw [A.change_eq]; exact k.2
  exact ((l.rear j).chain q).chain (d.front s)

def atlas : World.HeatAtlas X U₀ where
  tiles := {C | ∃ A ∈ r.patches, ∃ l : A.Chart T α, C = A.tile l}
  covers := by
    intro p h
    obtain ⟨A,m,s⟩ := r.cover p h
    obtain ⟨l,v⟩ := r.solve A m _ (A.map.map_source s)
    exact ⟨A.tile l,⟨A,m,l,rfl⟩,s,v⟩
  gauged := by
    rintro _ ⟨A,m,l,rfl⟩ p v
    exact gauged l.classical v
  smooth := by
    rintro _ ⟨A,m,l,rfl⟩ p v
    exact smooth_inverse l.classical v
  overlap := by
    rintro _ ⟨A,m,l,rfl⟩ _ ⟨B,n,d,rfl⟩ p u v
    exact r.compatible m n u v

end RawAtlas

end Ricci5.Channel
