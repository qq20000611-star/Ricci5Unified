import Ricci5.KummerHorizonRates

/-! # Vanishing of the difference between the geometric and the Cartesian equations -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Horizon

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open ProductAtlas BaseMetric Mark Collar
open AtlasHeat Parametrix
variable [FlatShape] {x y : E} {t r a b S T α : ℝ} {q w : C2} {v u : Spin} {j : J} {z : Y}

open Kummer.Residual (Jet Sharp spatial Form)
open HeatGauge (eu)
open Spatial (sharp)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : V → E → Fibre} {c : V} {U : J → Field}

open Kummer.Residual (lich flatLap flat_lichnerowicz)
open Spatial (unit)
variable {p : Ultrafilter ℕ} {l : Filter ℕ} {G : ℕ → State} {H : State}

variable {W : ℕ → J → Field}
open Puncture Cylinder

omit [FlatShape] in
theorem current (h : Tendsto G p (𝓝 H))
    (b : ∀ j, Convergence p (fun i => W i j) z) (j : J) :
    Tendsto (fun i => eval (G i) (W i) j z) p
      (𝓝 (eval H (fun d => Cylinder.limit p (fun i => W i d)) j z)) := by
  unfold eval
  refine ((b j).time.sub (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
    (A_rate (z:=z) h i k).mul ((b j).d2 i k))).sub ?_
  apply tendsto_finsetSum
  intro d _
  exact ((row_rate h j (testD d)).mul (b d).value).add
    (tendsto_finsetSum _ fun i _ => (row_rate h j (testB d i)).mul ((b d).first i))

theorem eval_flat (U : J → Field) (j : J) (z : Y) : eval frozen U j z = deficit (U j) z := by
  rw [eval,show matrix frozen = euclidean from rfl,deficit]
  simp [Coeff.contract,flat_A,flat_B,flat_D]

theorem difference (h : Tendsto G p (𝓝 frozen))
    (b : ∀ j, Convergence p (fun i => W i j) z) (j : J) :
    Tendsto (fun i => deficit (W i j) z - eval (G i) (W i) j z) p (𝓝 0) := by
  have a := current (G:=fun _ => frozen) tendsto_const_nhds b j
  have e := a.sub (current h b j)
  simp only [sub_self,eval_flat] at e
  exact e

end Ricci5.Horizon
