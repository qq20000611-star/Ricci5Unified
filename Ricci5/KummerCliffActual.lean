import Ricci5.KummerWeldAtlas

/-! # Covariant coefficients in the original chart of a welded solution -/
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

omit [FlatShape] in
theorem reads_inverse {a : Channel.Law} {G : Weld.State} (r : G.Reads a z) :
    (HeatGauge.symbolAt a.m z)⁻¹ = Matrix.of (Balance.bilinear frame G.g.val) := by
  change (Matrix.of (fun i j => a.m i j z))⁻¹ = _
  rw [r.matrix]
  apply Matrix.inv_eq_right_inv
  ext i j
  have e := congrArg (fun w => G.g.val w (frame.e j)) (frame.expand (G.B (frame.l i)))
  simp only [map_sum,map_smul,sum_apply,smul_apply,
    smul_eq_mul,r.actual.right,Epoch.axial.basis i j] at e
  simpa only [Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply,
    Balance.co_row r.actual,Balance.components,Balance.bilinear] using e

theorem actual (s₀ : Solution L l) (m : (t,eu x) ∈ region L A) (i j : Ix) :
    HeatGauge.field (law s₀ A).m t x i j =
      (Weld.state s₀ A (t,eu x)).g.val (frame.e i) (frame.e j) := by
  rw [HeatGauge.field,reads_inverse (Weld.reads s₀ m)]
  rfl

end Ricci5.Cliff
