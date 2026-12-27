import Ricci5.KummerCliffAxes
import Ricci5.CoreJets

/-! # Converting a bounded parabolic observation into a spatial two-jet estimate -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open BaseMetric (placed tangent height lateral Good)
open Canvas (Room frame decode sample point plate)
open AxialFamily (patch fits)
open HeatGauge (eu)
open AtlasHeat Parametrix
open Nonlinear (Solution)
open Epoch (stop region perturb law chart)
variable [FlatShape] {L : Kummer.Main.Setup} {l t : ℝ} {A : Site} {z : Y} {x : Space5}
open EguchiHanson LocalMetric AdaptedGeometry
open Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open BoltFrame (encode)
variable {s₀ : Solution L l} {p q : C2} {r : ℝ} {v : Spin} {i j : Fin 4}
open Outside (duration duration_pos)
open Epoch (input)
variable {θ : ℝ} {u : Space4}
open Kummer.CapScale (dilate)
open Spatial (unit)
open Nonlinear (order)

variable {τ α M : ℝ} {F : Field}
open Convey (Zone)

def test (L : Kummer.Main.Setup) (τ : ℝ) (F : Field) (x : Space4) := F (τ,focus L x)
def coefficient (L : Kummer.Main.Setup) := (Reading.shrink L)⁻¹
def loss (L : Kummer.Main.Setup) :=
  max 1 (max |coefficient L| (|coefficient L| * |coefficient L|))

theorem direction (i : Fin 4) (h : DifferentiableAt ℝ (AtlasHeat.slice F τ) (focus L u)) :
    partialDeriv (test L τ F) i u = coefficient L * test L τ (ds i.succ F) u := by
  have e := (h.hasFDerivAt.comp u (focus L).hasFDerivAt).fderiv
  change fderiv ℝ (AtlasHeat.slice F τ ∘ focus L) u (unit i) = _
  rw [e,ContinuousLinearMap.comp_apply,focus_unit,map_smul]
  rfl

theorem second_direction (i j : Fin 4)
    (h : ContDiffAt ℝ 2 (AtlasHeat.slice F τ) (focus L u)) :
    partialDeriv (partialDeriv (test L τ F) i) j u =
      coefficient L * (coefficient L * test L τ (ds j.succ (ds i.succ F)) u) := by
  have c : partialDeriv (test L τ F) i =ᶠ[𝓝 u]
      fun y => coefficient L * test L τ (ds i.succ F) y := by
    filter_upwards [(focus L).continuous.continuousAt.eventually
      (h.eventually (by norm_num))] with y q
    exact direction i (q.differentiableAt (by norm_num))
  rw [partial_germ_eq c,partial_scale,direction]
  exact dx_diff h i.succ

theorem smooth_test (m : (τ,0) ∈ Zone) (h : Glass.Estimate Zone 1 α M F)
    (L : Kummer.Main.Setup) : ContDiffAt ℝ 2 (test L τ F) 0 := by
  have d := (h.smooth _ m).space
  change ContDiffAt ℝ 2 (AtlasHeat.slice F τ) 0 at d
  rw [←map_zero (focus L)] at d
  exact d.comp _ (focus L).contDiff.contDiffAt

theorem bounded_test (m : (τ,0) ∈ Zone) (h : Glass.Estimate Zone 1 α M F)
    (L : Kummer.Main.Setup) (a : SpatialJet 4) :
    |a.eval (test L τ F) 0| ≤ loss L * M := by
  have d := (h.smooth _ m).space
  change ContDiffAt ℝ 2 (AtlasHeat.slice F τ) 0 at d
  rw [←map_zero (focus L)] at d
  cases a with
  | value =>
    rw [SpatialJet.eval,test,map_zero]
    exact (h.bound.sup [] (by simp) _ m).trans (le_mul_of_one_le_left h.nn (le_max_left _ _))
  | first i =>
    rw [SpatialJet.eval,direction i (d.differentiableAt (by norm_num)),test,map_zero,abs_mul]
    exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (h.bound.sup [some i.succ] (by simp [cost]) _ m) (abs_nonneg _)
      (zero_le_one.trans (le_max_left _ _))
  | second i j =>
    rw [SpatialJet.eval,second_direction i j d,test,map_zero,←mul_assoc,abs_mul,abs_mul]
    exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
      (h.bound.sup [some j.succ,some i.succ] (by simp [cost]) _ m) (abs_nonneg _)
      (zero_le_one.trans (le_max_left _ _))

omit [FlatShape] in
theorem eval_scale (a : SpatialJet 4) (b : ℝ) (f : Space4 → ℝ) :
    a.eval (fun x => b * f x) 0 = b * a.eval f 0 := by
  cases a with
  | value => rfl
  | first i => exact partial_scale _ _ _ _
  | second i j =>
    rw [SpatialJet.eval,SpatialJet.eval,
      show partialDeriv (fun x => b * f x) i = fun y => b * partialDeriv f i y from
        funext fun y => partial_scale _ _ _ _,partial_scale]

end Ricci5.Cliff
