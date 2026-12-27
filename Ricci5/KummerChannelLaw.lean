import Ricci5.KummerChannelReverse

/-! # A coordinate-free germ condition for the scalar heat operator -/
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

structure Law where
  m : Ix → Ix → Field
  b : Ix → Field

def Law.act (a : Law) (T : ℝ) (F : Field) (z : Y) :=
  (chartOp a.m).principal T F z - advect a.b F z

def prior (T α : ℝ) (F : Field) (z : Y) :=
  ∀ᶠ y in 𝓝 z, Second T α F y

def base (a : Law) (z : Y) := mat (evaluateAt a.m z)

def diff (φ : Ix → Field) (z : Y) := mat (jacobian φ z)

structure Morph (T α : ℝ) (a b : Law) (φ : Ix → Field) (z : Y) : Prop where
  localMap : MapAt (moveTo φ) z
  frame : IsUnit (diff φ z)
  push : base b (moveTo φ z) = diff φ z * base a z * (diff φ z)ᵀ
  transfer : ∀ F, prior T α F (moveTo φ z) → prior T α (F ∘ moveTo φ) z
  equation : ∀ F, prior T α F (moveTo φ z) → a.act T (F ∘ moveTo φ) z = b.act T F (moveTo φ z)

theorem prior.of_high (o : IsOpen D) (h : high T α D F) (l : z ∈ D) : prior T α F z :=
  (o.eventually_mem l).mono h

theorem act_congr (a : Law) (m : z ∈ slab T) (e : F =ᶠ[𝓝 z] G) :
    a.act T F z = a.act T G z := by
  simp only [Law.act,Box.principal_same _ m (e.filter_mono nhdsWithin_le_nhds),advect,
    fun i => (same_ds e i).eq_of_nhds]

theorem through (r : Sheet T α φ ψ D R) (x : z ∈ D) (l : prior T α F z) :
    ∃ S, z ∈ S ∧ S ⊆ D ∧ IsOpen S ∧ high T α S F := by
  obtain ⟨S,u,e,v⟩ := _root_.mem_nhds_iff.mp ((r.source.openSet.eventually_mem x).and l)
  exact ⟨S,v,fun _ w => (u w).1,e,fun _ w => (u w).2⟩

theorem back (r : Sheet T α φ ψ D R) (h : y ∈ R) (l : prior T α F (moveTo ψ y)) :
    prior T α (F ∘ moveTo ψ) y := by
  obtain ⟨S,u,e,v,w⟩ := through r (r.backward h) l
  have m := restrict r v e
  exact prior.of_high m.target.openSet (m.transfer w) ⟨h,u⟩

end Ricci5.Channel
