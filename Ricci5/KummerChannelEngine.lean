import Ricci5.KummerChannelSmooth

/-! # Construction of an invertible heat chart from a raw compensated evolution -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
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

structure Engine (T α : ℝ) (a : Law) (D : Set Y) where
  φ : Ix → Field
  ψ : Ix → Field
  S : Set Y
  R : Set Y
  patch : S ⊆ D
  sheet : Sheet T α φ ψ S R
  n : Ix → Ix → Field
  classical : HeatGauge.Classical T α n R
  rule : ∀ z ∈ S, carries T a (plain n) φ z

def Solved (T α : ℝ) (a : Law) (D : Set Y) :=
  ∀ z ∈ D, ∃ e : Engine T α a D, z ∈ e.S

variable {I : Type*} [Fintype I] {ξ : I → Field} {Z : I → Ix → Field} {v : Ix → Field}

theorem of_raw (h : Raw T α q v Z ξ m D) :
    Solved T α ⟨q.A,rawDrift T q v Z ξ⟩ D := by
  intro z d
  obtain ⟨φ,ψ,S,R,u,o,r,a⟩ := HeatGauge.classical_at h d
  refine ⟨⟨φ,ψ,S,R,o,r.toSheet,_,a,fun y l => ?_⟩,u⟩
  refine ⟨pull_symbol (q:=q) r.toSheet l,fun i => ?_⟩
  have w := (((r.metric y l).coord i).near.self_of_nhdsWithin (r.source.slabSet l)).2.2
  change q.principal T (φ i) y - advect (rawDrift T q v Z ξ) (φ i) y = -(0:ℝ)
  rw [w,sub_self,neg_zero]

namespace Engine
variable (e : Engine T α a D)

theorem front (h : z ∈ e.S) : Morph T α a (plain e.n) e.φ z :=
  forward e.sheet h (e.rule _ h)

theorem rear (h : y ∈ e.R) : Morph T α (plain e.n) a e.ψ y :=
  backward e.sheet h (e.rule _ (e.sheet.backward h))

end Engine

end Ricci5.Channel
