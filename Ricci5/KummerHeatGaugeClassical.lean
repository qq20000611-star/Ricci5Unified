import Ricci5.KummerHeatGaugeConvert

/-! # Smooth cometric charts on the open slab and inversion in spacetime -/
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

def symbolAt (m : Ix → Ix → Field) (z : Y) : MetricMatrix := mat (evaluateAt m z)

def field (m : Ix → Ix → Field) (t : ℝ) (x : Space5) := (symbolAt m (t,eu x))⁻¹

structure Classical (T α : ℝ) (m : Ix → Ix → Field) (D : Set Y) : Prop where
  domain : Interior T α D
  positive : ∀ z ∈ D, Positive (symbolAt m z)
  smooth : ∀ i j, ContDiffOn ℝ ∞ (m i j) D
  equation : ∀ i j, EqOn ((chartOp m).principal T (m i j)) (Ricci5.Bochner.remainder m i j) D

theorem posdef {b : MetricMatrix} (p : Positive b) : b.PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,fun v u => ?_⟩
  · ext i j
    simpa using p.1 j i
  · rw [show star v = v by simp]; exact p.2 v u

namespace Classical
variable (r : Classical T α m D)
include r

theorem pos (u : z ∈ D) : (symbolAt m z).PosDef := posdef (r.positive z u)

theorem inv_smooth (i j : Ix) : ContDiffOn ℝ ∞ (fun y => (symbolAt m y)⁻¹ i j) D := by
  apply contDiffOn_infty.mpr
  intro n
  exact ((r.domain.mixes n).inverse (m:=symbolAt m)
    (fun k l => (r.domain.classical (r.smooth k l) n).first)
    (fun y h => pos_inv (a:=evaluateAt m y) (r.positive y h)) i j).2

theorem timeD (h : (t,eu x) ∈ D) :
    TimeDiff (fun s => symbolAt m (s,eu x)) t ∧ TimeDiff (fun s => field m s x) t := by
  have c : DifferentiableAt ℝ (fun s : ℝ => (s,eu x)) t := by fun_prop
  have w := r.domain.openSet.mem_nhds h
  exact ⟨fun i j => (((r.smooth i j).contDiffAt w).differentiableAt (by simp)).comp t c,
    fun i j => by
      let f := fun y => (symbolAt m y)⁻¹ i j
      have d : DifferentiableAt ℝ f (t,eu x) :=
        ((r.inv_smooth i j).contDiffAt w).differentiableAt (by simp)
      exact d.comp t c⟩

theorem regular (h : (t,eu x) ∈ D) : RegularAt (field m t) x := by
  have c : ContDiff ℝ ∞ (fun y => (t,eu y)) := by fun_prop
  have w := r.domain.openSet.mem_nhds h
  exact ⟨(c.continuous.continuousAt.eventually w).mono fun y v => (r.pos v).inv,
    fun i j => (((r.inv_smooth i j).contDiffAt w).comp x c.contDiffAt).of_le (by simp)⟩

theorem inverse (h : (t,eu x) ∈ D) : (field m t x)⁻¹ = symbolAt m (t,eu x) := by
  rw [field,nonsing_inv_nonsing_inv _ (r.pos h).det_pos.ne'.isUnit]

end Classical

end Ricci5.HeatGauge
