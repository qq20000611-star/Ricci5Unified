import Ricci5.KummerHeatChangeDrift

/-! # Interior smoothing in a parabolic chart with moving phase -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.HeatChange

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

variable {I : Type*} [Fintype I] {ξ : I → Field} {b : Ix → Field} {Z : I → Ix → Field}
  {m : Ix → Ix → Field}

structure RegularChart (T α : ℝ) (q : Coeff J) (b : Ix → Field) (Z : I → Ix → Field)
    (ξ : I → Field) (m : Ix → Ix → Field) (φ ψ : Ix → Field) (D R : Set Y) :
    Prop extends Sheet T α φ ψ D R where
  metric : ∀ z ∈ D, Moving T α q b Z ξ m φ z

namespace RegularChart
variable (r : RegularChart T α q b Z ξ m φ ψ D R)
include r

theorem positive (y : Y) (h : y ∈ R) : pos (pullOp q φ ψ) y := by
  have e := r.toSheet.pos (r.backward h) (r.metric _ (r.backward h)).frame.elliptic.positive
  rwa [r.right h] at e

theorem represents (i j : Ix) (h : y ∈ R) :
    image m Z ξ φ i j ∘ moveTo ψ =ᶠ[𝓝 y] (pullOp q φ ψ).A i j := by
  filter_upwards [r.target.openSet.mem_nhds h] with u l
  exact congrArg (fun A : Square => A i j) (r.metric _ (r.backward l)).values

theorem highA (i j : Ix) : high T α R ((pullOp q φ ψ).A i j) := fun y h =>
  (r.transfer (F:=image m Z ξ φ i j) (fun z d => (r.metric z d).regular i j) y h).congr
    (r.represents i j h)

theorem transform (h : high T α D F) (d : z ∈ D) :
    (pullOp q φ ψ).principal T (F ∘ moveTo ψ) (moveTo φ z) = driving T q b Z ξ F z :=
  r.heat_chain h d (fun j =>
    (((r.metric z d).coord j).near.self_of_nhdsWithin (r.source.slabSet d)).2.2)

theorem field (d : z ∈ D) :
    fieldD (pullOp q φ ψ).A (moveTo φ z) = productD q φ (image m Z ξ φ) z := by
  funext i j k
  have e := r.along_chain (F:=image m Z ξ φ j k) (fun x u => (r.metric x u).regular j k)
    d q (r.metric z d).frame.elliptic.positive i
  refine Eq.trans ?_ e.symm
  exact Finset.sum_congr rfl fun l _ => congrArg (_ * ·)
    (same_ds (r.represents j k (r.forward d)) l).eq_of_nhds.symm

theorem equation (i j : Ix) :
    EqOn ((pullOp q φ ψ).principal T ((pullOp q φ ψ).A i j))
      (Bochner.remainder (pullOp q φ ψ).A i j) R := by
  have e (z) (d : z ∈ D) : (pullOp q φ ψ).principal T ((pullOp q φ ψ).A i j) (moveTo φ z) =
      Bochner.remainder (pullOp q φ ψ).A i j (moveTo φ z) := by
    have l := r.forward d
    have p := (r.metric z d).values
    have v : evaluateAt (pullOp q φ ψ).A (moveTo φ z) = evaluateAt (image m Z ξ φ) z :=
      (funext fun a => funext (r.pull_values q d a)).trans p.symm
    rw [←Upgrade.Box.principal_same (pullOp q φ ψ) (r.target.slabSet l)
      ((r.represents i j l).filter_mono nhdsWithin_le_nhds),
      r.transform (fun x u => (r.metric x u).regular i j) d,(r.metric z d).equation,
      Bochner.remainder,r.field d,v]
  intro y h
  simpa only [r.right h] using e _ (r.backward h)

theorem smooth_symbol (i j : Ix) : ContDiffOn ℝ ∞ ((pullOp q φ ψ).A i j) R :=
  regularity (m:=(pullOp q φ ψ).A) r.target r.positive r.highA r.equation i j

end RegularChart

end Ricci5.HeatChange
