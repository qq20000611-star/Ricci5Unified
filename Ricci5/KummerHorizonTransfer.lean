import Ricci5.KummerHorizonJet

/-! # Transfer from a genuine metric germ to smooth variables for its principal and lower order terms -/
set_option maxHeartbeats 270000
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

omit [FlatShape]
open Kummer.Residual (DualAt)
variable {f f' : E → Fibre}

def pair (f : E → Fibre) (x : E) : Jet Space5 × Sharp Space5 :=
  (jet f x,(build (f x)).inverse)

theorem inverse_eq (a : (ProductAtlas.sq (f x)).PosDef) : (build (f x)).inverse = dual f x :=
  (Spatial.dual a).inverse

theorem base_smooth {H : V → Fibre} {p : V} (h : ContDiffAt ℝ ∞ H p) :
    ContDiffAt ℝ ∞ (fun y => build (H y)) p := by
  exact Spatial.smooth (G:=fun y => ProductAtlas.sq (H y))
    (fun i j => contDiffAt_pi.mp h (key i j))

theorem inv_smooth {H : V → Fibre} {p : V} (h : ContDiffAt ℝ ∞ H p)
    (a : (ProductAtlas.sq (H p)).PosDef) :
    ContDiffAt ℝ ∞ (fun y => (build (H y)).inverse) p := by
  have b : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (build (H p)) :=
    (Spatial.dual a).smooth ∞
  exact b.comp p (f:=fun y => build (H y)) (base_smooth h)

theorem pair_smooth (h : ContDiffAt ℝ ∞ (Function.uncurry g) (c,x))
    (a : (ProductAtlas.sq (g c x)).PosDef) :
    ContDiffAt ℝ ∞ (fun p : V × E => pair (g p.1) p.2) (c,x) := by
  unfold pair
  exact (jet_smooth h).prodMk (inv_smooth h a)

theorem jet_congr (h : f =ᶠ[𝓝 x] f') : jet f x = jet f' x := by
  have d : tensor f =ᶠ[𝓝 (eu.symm x)] tensor f' := by
    have e := eu.continuous.continuousAt (x:=eu.symm x)
    filter_upwards [e.eventually (show f =ᶠ[𝓝 (eu (eu.symm x))] f' by simpa)] with y l
    exact congrArg build l
  exact Prod.ext d.eq_of_nhds (Prod.ext (d.fderiv_eq (𝕜:=ℝ)) (d.fderiv (𝕜:=ℝ)).fderiv_eq)

theorem read_pair (h : f =ᶠ[𝓝 x] fun y => live U (t,y))
    (a : (ProductAtlas.sq (live U (t,x))).PosDef) :
    pair f x = (layer U (t,x),raise U (t,x)) := by
  unfold pair
  rw [jet_congr h,show f x = live U (t,x) from h.eq_of_nhds]
  have e : (build (live U (t,x))).inverse = raise U (t,x) := (Spatial.dual a).inverse
  rw [e]
  rfl

end Ricci5.Horizon
