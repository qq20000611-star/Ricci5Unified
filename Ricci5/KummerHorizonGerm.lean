import Ricci5.KummerHorizonDeficit

/-! # Uniform local expressions for the exterior geometry at the collapsing parameter -/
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

def liftField (s : Fits S) (v : Spin) (x : E) := live (component (Frozen.model s v)) (0,x)
abbrev Param := ℝ × Spin

def args (v : Spin) : Param := (cost v 1,face v)
def radial (S : ℝ) (x : E) (q : C2) (a : Param) (y : E) :=
  profile (1/S) a.1 a.2 (q+lateral (y-x))

theorem flat_radial (S : ℝ) (x : E) (q : C2) (v : Spin) :
    radial S x q (0,v) = fun _ => standard := funext fun _ => boundary _ _ _

theorem regular_radial (S : ℝ) (x : E) (k : v ∈ directions) (e : 0 < flatNorm q) :
    ContDiffAt ℝ ∞ (Function.uncurry (radial S x q)) ((0,v),x) := by
  have w : 0 < flatNorm (q+lateral (x-x)) := by simpa [lateral]
  exact profiles (p:=((0,v),x)) (D:=fun z : Param × E => z.1.2) (B:=fun z => z.1.1)
    (A:=fun _ => 1/S) (Q:=fun z => q+lateral (z.2-x)) (allowed k) w le_rfl
    contDiffAt_const (by fun_prop) (by fun_prop) (by unfold lateral; fun_prop)

theorem at_stem (h : Stem x b₀ q d) (s : Fits S) (a : Band v)
    (m : 128*scale v < flatNorm q) :
    radial S x q (args v) =ᶠ[𝓝 x] liftField s v := by
  have k : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
    simpa using! (((continuous_id'.sub continuous_const) : Continuous fun y => y-x).continuousAt
      (x:=x)).tendsto
  have w : Continuous (fun y : E => flatNorm (q+lateral (y-x))) := by
    unfold lateral flatNorm; fun_prop
  filter_upwards [k.eventually h.near,w.continuousAt.eventually (lt_mem_nhds
    (show 128*scale v < flatNorm (q+lateral (x-x)) by simpa [lateral]))] with y e r
  rw [add_sub_cancel] at e
  rw [liftField,e.metric s a]
  have l := surface (q:=q+lateral (y-x)) a zero_lt_one (by rwa [one_smul]) S
  simpa only [one_smul,one_pow,radial,args] using l.symm

end Ricci5.Horizon
