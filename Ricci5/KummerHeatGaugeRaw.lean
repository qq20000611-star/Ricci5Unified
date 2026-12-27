import Ricci5.KummerHeatGaugeClassical
import Ricci5.KummerLocalCoordsCanonical

/-! # Heat coordinates induce a smooth classical cometric -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.HeatGauge

open LocalMetric LocalMetric.ShiftedSlice
open LocalMetric.ShiftedSlice.Bochner
local notation "∂₀" => partialDeriv
local notation "Γ" => christoffel
variable {g : Space5 → MetricMatrix} {x : Space5} {p v : Space5} {i j k : Index5}

open Kummer.AxisHeat Parametrix HeatJet Ricci5.Bochner
local notation "N" => Ricci5.Bochner.inner
variable {a : Square}

open AtlasHeat hiding Square
open Upgrade Bootstrap
variable {F : Field} {D : Set Y} {α T t : ℝ} {m : Ix → Ix → Field} {z : Y}

open HeatChange LocalCoords
variable {I J : Type*} [Fintype I] {q : Coeff J} {ξ : I → Field} {b : Ix → Field}
  {Z : I → Ix → Field} {φ ψ : Ix → Field} {R : Set Y}

theorem classical (r : RegularChart T α q b Z ξ m φ ψ D R) :
    Classical T α (pullOp q φ ψ).A R :=
  ⟨r.target,r.positive,r.smooth_symbol,r.equation⟩

theorem classical_at (r : Raw T α q b Z ξ m D) (x : z ∈ D) :
    ∃ φ ψ S R, z ∈ S ∧ S ⊆ D ∧ RegularChart T α q b Z ξ m φ ψ S R ∧
      Classical T α (pullOp q φ ψ).A R := by
  obtain ⟨φ,ψ,S,R,h,d,c⟩ := r.chart x
  exact ⟨φ,ψ,S,R,h,d,c,classical c⟩

end Ricci5.HeatGauge
