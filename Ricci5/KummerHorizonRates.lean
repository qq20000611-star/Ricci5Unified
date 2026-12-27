import Ricci5.KummerHorizonFlat

/-! # The operator at one space-time point as a continuous function of the background jet -/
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

omit [FlatShape]

def matrix (H : State) := coefficients (fun _ => H.1) (fun _ => H.2)

def eval (H : State) (U : J → Field) (j : J) (z : Y) :=
  Puncture.tempo (U j) z - (∑ i, ∑ k, (matrix H).A i k z * ds i (ds k (U j)) z) -
    ∑ d, (matrix H).contract j d (U d) z

theorem eval_eq (A : Geometry) (B : Raises) (m : z.1 ∈ Ioo 0 T)
    (h : ∀ j, Smooth T (U j) z) (j : J) :
    eval (A z,B z) U j z = heat T U A B z j := by
  rw [←heat_op A B h,eval,Puncture.tempo_eq m]
  rfl

theorem A_rate (h : Tendsto G l (𝓝 H)) (i k : Ix) :
    Tendsto (fun m => (matrix (G m)).A i k z) l (𝓝 ((matrix H).A i k z)) := by
  let f (d : State) := d.2 ((Spatial.standard 5).l i) k
  have e : Continuous f := by unfold f; fun_prop
  exact (e.tendsto _).comp h

theorem row_rate (h : Tendsto G l (𝓝 H)) (j : J) (W : Jet Space5) :
    Tendsto (fun m => row (G m).1 (G m).2 j W) l (𝓝 (row H.1 H.2 j W)) := by
  let f (d : State) := lich (Spatial.standard 5) d.1 d.2 W (unit j.val.1) (unit j.val.2)
  have e : ContDiff ℝ 1 f := by unfold f; fun_prop
  exact (e.continuous.tendsto _).comp h

end Ricci5.Horizon
