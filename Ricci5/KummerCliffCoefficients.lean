import Ricci5.KummerCliffChart

/-! # Identifying the physical metric along vertical vectors and the reflection axis -/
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

open Kummer.Residual (shear up)
open Epoch (input)

theorem physical (s₀ : Solution L l) (A : Site) (z : Y) (w u : Room) :
    (Weld.state s₀ A z).g.val w u =
      ((chart s₀ A).g z).x (shear (input s₀ A z).shift.β w) (shear (input s₀ A z).shift.β u) := rfl

theorem physical_vertical (s₀ : Solution L l) (A : Site) (z : Y) (i j : Fin 4) :
    (Weld.state s₀ A z).g.val (frame.e i.succ) (frame.e j.succ) =
      Render.element frame (chart s₀ A).g i.succ j.succ z := by
  rw [physical,Render.element,canonical_side,canonical_side]
  change ((chart s₀ A).g z).x (shear _ (up (basis i))) (shear _ (up (basis j))) = _
  rw [Residual.shear_up,Residual.shear_up]
  rfl

theorem vertical_diff (s₀ : Solution L l) (m : (t,0) ∈ region L A) (i j : Fin 4) :
    ContDiffAt ℝ 2 (fun x => HeatGauge.field (law s₀ A).m t x i.succ j.succ) 0 := by
  have k := ((Epoch.coeff s₀ m i.succ j.succ).smooth.self_of_nhdsWithin
    ((Epoch.interior L A).slabSet m)).space
  change ContDiffAt ℝ 2 (AtlasHeat.slice _ t) 0 at k
  rw [← map_zero eu] at k
  apply (k.comp 0 eu.contDiff.contDiffAt).congr_of_eventuallyEq
  filter_upwards [nearby m] with x n
  rw [actual s₀ n, physical_vertical]
  rfl

omit [FlatShape] in
theorem decode_e (h : Fibre) (i j : Ix) : decode h (frame.e i) (frame.e j) = h (key i j) := by
  rw [Canvas.decode_apply,←Epoch.step,←Epoch.step,placed.apply_symm_apply,
    placed.apply_symm_apply,value_e]

theorem adapted (s₀ : Solution L l) (A : Site) (z : Y) (i j : Ix) :
    ((chart s₀ A).g z).x (frame.e i) (frame.e j) =
    ((plate patch A.index).product ((Epoch.line s₀ z).value,lateral z.2)) (frame.e i) (frame.e j)
      + perturb s₀ A (key i j) z := by
  rw [Epoch.value_eq]
  exact congrArg (_ + ·) (decode_e (live (perturb s₀ A) z) i j)

theorem vertical (s₀ : Solution L l) (m : (t,eu x) ∈ region L A) (i j : Fin 4) :
    HeatGauge.field (law s₀ A).m t x i.succ j.succ =
      Collar.vertical patch (Epoch.line s₀ (t,eu x)).value A.index (lateral (eu x)) (basis i) (basis j)
      + perturb s₀ A (key i.succ j.succ) (t,eu x) := by
  rw [actual s₀ m,physical_vertical,Render.element,adapted,canonical_side,canonical_side,
    Pencil.Sheet.product,Residual.block_apply]
  simp only [show Residual.q ((0:ℝ),basis i) = 0 from rfl, mul_zero,zero_mul,zero_add]
  rfl

theorem mixed (s₀ : Solution L l) (m : (t,eu x) ∈ region L A)
    (d : (Epoch.line s₀ (t,eu x)).slope = 0) (i : Fin 4) :
    HeatGauge.field (law s₀ A).m t x i.succ 0 =
      perturb s₀ A (key i.succ 0) (t,eu x) := by
  have a : (input s₀ A (t,eu x)).shift.β = 0 := by
    change ((plate patch A.index).shear (Epoch.line s₀ (t,eu x)) (lateral (eu x))).β = _
    rw [Pencil.Sheet.shear_val,d,map_zero,neg_zero]
  rw [actual s₀ m,physical,a,Residual.shear_zero,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply,adapted,canonical_side,canonical_axis,Pencil.Sheet.product,
    Residual.block_apply]
  simp only [show Residual.q ((0:ℝ),basis i) = 0 from rfl,
    show Residual.v ((1:ℝ),(0:C2)) = 0 from rfl,mul_zero,zero_mul,zero_add,map_zero]

end Ricci5.Cliff
