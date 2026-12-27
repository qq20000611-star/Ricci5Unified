import Ricci5.KummerHeatGaugeClassical

/-! # The classical heat system in the original coordinate convention -/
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

namespace Classical
variable (r : Classical T α m D)
include r

theorem entries (h : (t,eu x) ∈ D) : A (field m t) x = evaluateAt m (t,eu x) := by
  funext i j
  exact congrArg (fun b : MetricMatrix => b i j) (r.inverse h)

theorem partial_eq (h : (t,eu x) ∈ D) (i j k : Ix) :
    ∂₀ (fun y => A (field m t) y i j) k x = ds k (m i j) (t,eu x) := by
  have w := r.domain.openSet.mem_nhds h
  have c : ContinuousAt (fun y => (t,eu y)) x := by fun_prop
  have e : (fun y => A (field m t) y i j) =ᶠ[𝓝 x] atTime (m i j) t :=
    (c.eventually w).mono fun y u => congrArg (fun b : Square => b i j) (r.entries u)
  rw [partial_germ_eq e,eu_partial (((r.smooth i j).contDiffAt w).differentiableAt (by simp))]

theorem second (h : (t,eu x) ∈ D) (i j k l : Ix) :
    ∂₀ (∂₀ (fun y => A (field m t) y i j) l) k x = ds k (ds l (m i j)) (t,eu x) := by
  have w := r.domain.openSet.mem_nhds h
  have c : ContinuousAt (fun y => (t,eu y)) x := by fun_prop
  have e : ∂₀ (fun y => A (field m t) y i j) l =ᶠ[𝓝 x] atTime (ds l (m i j)) t :=
    (c.eventually w).mono fun _ u => r.partial_eq u i j l
  rw [partial_germ_eq e]
  exact eu_partial ((ds_c (n:=1) (((r.smooth i j).contDiffAt w).of_le (by simp)) l).differentiableAt
    (by norm_num)) k

theorem reaction (h : (t,eu x) ∈ D) :
    gradA (field m t) x = fieldD m (t,eu x) := by
  funext k i j
  simp only [gradA,fieldD,r.partial_eq h,r.entries h,evaluateAt]

theorem speed_eq (h : (t,eu x) ∈ D) (i j : Ix) :
    speed (fun u => symbolAt m (u,eu x)) t i j = system (field m t) x i j := by
  have e := r.equation i j h
  rw [Coeff.principal,eu_time r.domain h] at e
  rw [system,r.reaction h,r.entries h]
  simp only [Pi.add_apply,lap,r.inverse h]
  simp only [r.second h]
  exact sub_eq_iff_eq_add'.mp e

end Classical

end Ricci5.HeatGauge
