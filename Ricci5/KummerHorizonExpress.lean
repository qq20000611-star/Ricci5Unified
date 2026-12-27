import Ricci5.KummerHorizonGerm

/-! # A single smooth realization near each regular exterior point -/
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

theorem regular_project (h : 0 < ρ x) : ContinuousAt project x := by
  obtain ⟨A,u,m⟩ := Outside.reader h
  have k : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
    simpa using! (((continuous_id'.sub continuous_const) : Continuous fun y => y-x).continuousAt
      (x:=x)).tendsto
  have l : ContinuousAt (fun y => A.chart.symm (u+(y-x))) x :=
    (A.chart.continuousAt_symm (by simpa using m.openSet : u+(x-x) ∈ A.chart.target)).comp
      (f:=fun y => u+(y-x)) (by fun_prop)
  apply l.congr
  filter_upwards [k.eventually m.around] with y e
  rw [add_sub_cancel] at e
  exact e.back

theorem at_free (s : Fits S) (k : 0 < ρ x) (a : Band v)
    (m : (project x).1 ∈ Kummer.exterior S) :
    (fun _ => standard) =ᶠ[𝓝 x] liftField s v := by
  filter_upwards [Outer.physical.radius.cont.continuousAt.eventually (lt_mem_nhds k),
    (regular_project k).fst.eventually ((Kummer.exterior_open S).eventually_mem m)] with y h e
  exact (Outside.free h s a e 0).symm

theorem express (s : Fits S) (k : 0 < ρ x) :
    ∃ G : Param → E → Fibre, (∀ v, G (0,v) = fun _ => standard) ∧
      (∀ v ∈ directions, ContDiffAt ℝ ∞ (Function.uncurry G) ((0,v),x)) ∧
      ∃ δ > 0, ∀ v : Spin, Mark.Band v → Mark.scale v < δ → G (args v) =ᶠ[𝓝 x] liftField s v := by
  rcases Outside.everywhere s k with h|⟨b,q,d,h⟩
  · exact ⟨fun _ _ => standard,fun _ => rfl,fun _ _ => contDiffAt_const,1,one_pos,
      fun _ a _ => at_free s k a h⟩
  exact ⟨radial S x q,flat_radial _ _ _,fun _ a => regular_radial S x a h.nonzero,
    flatNorm q/128,div_pos h.nonzero (by norm_num),fun _ a e => at_stem h s a (by linarith)⟩

end Ricci5.Horizon
