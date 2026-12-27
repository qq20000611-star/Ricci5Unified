import Ricci5.KummerLocalCoordsChart

/-! # Local smoothing atlas for a phase-dependent inverse metric -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.LocalCoords

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {b : Ix → Field} {φ : Ix → Field}

variable {I : Type*} [Fintype I] {ξ : I → Field} {Z : I → Ix → Field}
  {m : Ix → Ix → Field} {ψ : Ix → Field} {R : Set Y}

structure Raw (T α : ℝ) (q : Coeff J) (b : Ix → Field) (Z : I → Ix → Field)
    (ξ : I → Field) (m : Ix → Ix → Field) (D : Set Y) : Prop where
  domain : Interior T α D
  vertical : Vertical Z ξ
  metric : ∀ z ∈ D, Description T α q b Z ξ m z
  solution : ∀ z ∈ D, Evolution T q b Z ξ m z

namespace Raw
variable (r : Raw T α q b Z ξ m D)
include r

theorem data (x : z ∈ D) : DataAt T α q (rawDrift T q b Z ξ) z := by
  have e := (r.metric z x).frame
  exact ⟨e.elliptic.elliptic,e.local_drift⟩

theorem chart (x : z ∈ D) :
    ∃ φ ψ S R, z ∈ S ∧ S ⊆ D ∧ RegularChart T α q b Z ξ m φ ψ S R := by
  obtain ⟨φ,ψ,S,R,p,d,w,h⟩ := sheet_at r.domain x (fun _ v => r.data v)
  refine ⟨φ,ψ,S,R,p,d,w,fun y u => ⟨r.metric _ (d u),r.solution _ (d u),
    fun i => ?_,w.basis _ u⟩⟩
  exact ⟨r.domain.frac,r.domain.positive,r.domain.slabSet (d u),r.domain.after _ (d u),
    r.vertical,w.source.localize (fun v l => ⟨(r.metric v (d l)).frame,w.smooth i v l,
      h v l i⟩) u⟩

theorem smooth_coordinates (x : z ∈ D) :
    ∃ φ ψ S R, z ∈ S ∧ S ⊆ D ∧ RegularChart T α q b Z ξ m φ ψ S R ∧
      (∀ i j, ContDiffOn ℝ ∞ ((pullOp q φ ψ).A i j) R) ∧
      ∀ i j, EqOn ((pullOp q φ ψ).principal T ((pullOp q φ ψ).A i j))
        (Bochner.remainder (pullOp q φ ψ).A i j) R := by
  obtain ⟨φ,ψ,S,R,p,d,w⟩ := r.chart x
  exact ⟨φ,ψ,S,R,p,d,w,w.smooth_symbol,w.equation⟩

end Raw

end Ricci5.LocalCoords
