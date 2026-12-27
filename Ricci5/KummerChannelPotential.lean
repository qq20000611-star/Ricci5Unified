import Ricci5.KummerChannelTest
import Ricci5.KummerChannelLabel

/-! # Evaluation of the barrier cost directly in the original patch -/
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

variable {P : ℝ × X → ℝ}

def Patch.localField (A : Patch X) (P : ℝ × X → ℝ) : Field := P ∘ A.map.symm

def Patch.atCost (A : Patch X) (P : ℝ × X → ℝ) (T : ℝ) (w : ℝ × X) :=
  A.law.act T (A.localField P) (A.map w)

theorem Patch.potential (h : w ∈ A.active l) (k : prior T α (A.localField P) (A.map w)) :
    GaugeBound.Test (P ∘ (A.tile l).point) ((A.tile l).chart w) ∧
    GaugeBound.cost (A.tile l).metric (P ∘ (A.tile l).point) ((A.tile l).chart w) =
      A.atCost P T w := by
  let p := (A.tile l).chart w
  have d : pack p ∈ l.R := (A.tile l).maps h
  have t : moveTo l.ψ (pack p) = A.map w := by
    change moveTo l.ψ (pack (w.1,A.code l w)) = _
    rw [A.code_eq,l.sheet.left h.2]
  have j := l.rear d
  have g : prior T α (A.localField P) (moveTo l.ψ (pack p)) := by rwa [t]
  have f := (j.transfer _ g).self_of_nhds
  have eq : P ∘ (A.tile l).point = (A.localField P ∘ moveTo l.ψ) ∘ pack :=
    funext fun y => congrArg P (A.read_eq l y)
  rw [eq]
  refine ⟨test l.classical.domain d f,(cost l.classical d f).trans ?_⟩
  rw [j.equation _ g,t]
  rfl

def Patch.curved (A : Patch X) (l : A.Chart T α) (w : ℝ × X) : ℝ :=
  ScalarFlow.energy (HeatGauge.field l.n w.1) (A.code l w)

structure Potential (r : RawAtlas X T α (Ioo 0 T)) (P : ℝ × X → ℝ) (C K : ℝ) : Prop where
  positive : ∀ w : ℝ × X, w.1 ∈ Ioo 0 T → 0 ≤ P w
  estimate : ∀ w : ℝ × X, w.1 ∈ Ioo 0 T → ∃ A ∈ r.patches, w ∈ A.map.source ∧
    prior T α (A.localField P) (A.map w) ∧ ∃ d, ∀ l : A.Chart T α, A.map w ∈ l.S →
      Barrier.Zone C K d (A.curved l w) (A.atCost P T w)

variable {r : RawAtlas X T α (Ioo 0 T)}

theorem Potential.shield (e : Potential r P C K) : GaugeBound.Shield r.atlas P C K := by
  refine ⟨e.positive,?_⟩
  intro w h
  obtain ⟨A,m,q,k,d,b⟩ := e.estimate w h
  obtain ⟨l,v⟩ := r.solve _ m _ (A.map.map_source q)
  have u : w ∈ A.active l := ⟨q,v⟩
  obtain ⟨f,g⟩ := Patch.potential u k
  refine ⟨A.tile l,⟨A,m,l,rfl⟩,_,(A.tile l).maps u,(A.tile l).inv u,f,d,?_⟩
  rw [g]
  exact b l v

end Ricci5.Channel
