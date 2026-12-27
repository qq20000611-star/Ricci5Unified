import Ricci5.KummerHorizonExpress

/-! # Convergence of the full frozen spatial two-jet on the regular exterior -/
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

open Outside (ρ Reads Stem component project)
variable {s : Fits S} {F : ℕ → Spin} {b₀ : Tip} {d : Bool}

def state (s : Fits S) (v : Spin) (z : Y) : State :=
  let a := component (Frozen.model s v)
  (layer a z,raise a z)

theorem positive (s : Fits S) (k : 0 < ρ x) (a : Band v) (t : ℝ) :
    (ProductAtlas.sq (live (component (Frozen.model s v)) (t,x))).PosDef := by
  obtain ⟨A,u,m⟩ := Outside.reader k
  rw [m.read,←m.live_eq,m.frame_eq]
  exact BaseMetric.definite_iff.mp (BaseMetric.frozen_pos s a m.mem)

omit [FlatShape] in
theorem cost_zero (a : ∀ i, Band (F i)) (h : Tendsto (fun i => Mark.scale (F i)) l (𝓝 0)) :
    Tendsto (fun i => cost (F i) 1) l (𝓝 0) := by
  have e : (fun i => cost (F i) 1) = fun i => (Mark.scale (F i)^2)^2 := by
    funext i
    simp [cost,(a i).sq]
  rw [e]
  simpa using (h.pow 2).pow 2

theorem collapse (s : Fits S) (k : 0 < ρ x) (a : ∀ i, Band (F i))
    (d : ∀ i, face (F i) ∈ directions) (h : Tendsto (fun i => Mark.scale (F i)) p (𝓝 0))
    (t : ℝ) : Tendsto (fun i => state s (F i) (t,x)) p (𝓝 frozen) := by
  obtain ⟨M,m,b,δ,q,r⟩ := express s k
  obtain ⟨u,i,g⟩ := Cylinder.ultra_compact directions_compact (Eventually.of_forall d) (p:=p)
  have j : Tendsto (fun i => (args (F i),x)) p (𝓝 ((0,u),x)) :=
    ((cost_zero a h).prodMk_nhds g).prodMk_nhds tendsto_const_nhds
  have y : (ProductAtlas.sq (M (0,u) x)).PosDef := by rw [m]; exact definite
  have e := (pair_smooth (b u i) y).continuousAt.tendsto.comp j
  simp only [Function.comp_def,m,pair_const] at e
  apply e.congr'
  filter_upwards [h.eventually (gt_mem_nhds q)] with n l
  exact read_pair (x:=x) (t:=t) (U:=component (Frozen.model s (F n))) (r _ (a n) l)
    (positive s k (a n) t)

end Ricci5.Horizon
