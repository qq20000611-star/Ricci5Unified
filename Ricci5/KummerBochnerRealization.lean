import Ricci5.KummerBochnerDrift

/-! # Realization of the first order compatibility and heat covectors by a moving metric -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bochner

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {a : Square} {U₁ U₂ : Ix → Jet a} {g : Ix → Ix → Jet a} {w : Row}

open Jet
variable {u v : Ix → Jet a} {B₀ : Square} {C₀ : Row → Square}

variable {I : Type*} [Fintype I] {ξ : I → Field} {b : Ix → Field} {Z : I → Ix → Field}
  {m : Ix → Ix → Field} {φ : Ix → Field}

structure Description (T α : ℝ) (q : Coeff J) (b : Ix → Field) (Z : I → Ix → Field)
    (ξ : I → Field) (m : Ix → Ix → Field) (z : Y) : Prop where
  point : z ∈ slab T
  frame : PhaseFrame T α q b Z ξ z
  second : ∀ i j, Second T α (m i j) z
  symmetry : ∀ i j, m i j =ᶠ[𝓝 z] m j i
  coefficient : ∀ i j, q.A i j =ᶠ[𝓝 z] original m Z ξ i j

namespace Description
variable (r : Description T α q b Z ξ m z)
include r

theorem realize (i j : Ix) :
    Match z (q.A i j) (inverse T q z m Z ξ i j) := by
  have h := match_original r.point r.frame r.second i j
  have c := r.coefficient i j
  exact ⟨(r.frame.elliptic.first i j).near.self_of_nhdsWithin r.point,
    c.eq_of_nhds.trans h.value,fun l => (same_ds c l).eq_of_nhds.trans (h.space l)⟩

theorem metric : MetricJet (inverse T q z m Z ξ) := by
  refine ⟨push_symm (g:=matrix T q z m) ?_ _,fun i j => (r.realize i j).value.symm⟩
  intro i j
  have d := r.symmetry i j
  exact Jet.ext d.eq_of_nhds (funext fun l => (same_ds d l).eq_of_nhds)
    (Upgrade.Box.principal_same q r.point (d.filter_mono nhdsWithin_le_nhds))

theorem row (f : Second T α F z) :
    HeatRow (inverse T q z m Z ξ) (speed T q b Z ξ z) (speedD T q b Z ξ z)
      (partialHeat T q z b Z ξ F) := by
  refine ⟨fun i j => commute (f.smooth.self_of_nhdsWithin r.point).space j i,fun i => ?_⟩
  have a : price (inverse T q z m Z ξ) (derivs (partialHeat T q z b Z ξ F)) i =
      variation q i F z := by
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [(r.realize j k).space]
      exact congrArg (_ * ·) (commute (f.smooth.self_of_nhdsWithin r.point).space k j)
  rw [a,act]
  change transSource T q i (along Z F) ξ (advect b F) z + _ - _ = _
  rw [speed_eq r.point r.frame f]
  rw [show vals (partialHeat T q z b Z ξ F) = (fun j => ds j F z) from rfl]
  simp only [partialHeat,prolong]
  ring

end Description

end Ricci5.Bochner
