import Ricci5.KummerBallUniqueness

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Pass to an infimum of admissible bounds. The form itself is fixed
by uniqueness, so all pointwise inequalities pass to the limit without
requiring strong Hölder convergence or a minimising approximation. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open FlatHodge hiding OneForm

open Schauder.SecondOrder

private theorem close_constant {a F : ℝ} (q : ℝ → ℝ) (c : ContinuousAt q F)
    (h : ∀ b, F < b → a ≤ q b) : a ≤ q F := by
  apply ge_of_tendsto (c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi F)))
  exact (show ∀ᶠ b in 𝓝[>] F, F < b from self_mem_nhdsWithin).mono h

private theorem close_ball {F D α r : ℝ} {v : R → R} {o : R}
    (h : ∀ b, F < b → OnBall v o r α (D*b)) : OnBall v o r α (D*F) where
  value x hx := close_constant (D * ·) (by fun_prop) fun b hb => (h b hb).value x hx
  reg := (h _ (lt_add_one F)).reg
  grad x hx := close_constant (D * ·) (by fun_prop) fun b hb => (h b hb).grad x hx
  second x hx := close_constant (D * ·) (by fun_prop) fun b hb => (h b hb).second x hx
  osc x hx y hy := close_constant (fun b => D*b*dist x y^α) (by fun_prop)
    fun b hb => (h b hb).osc x hx y hy

theorem BallSolution.of_lt {P : BackgroundScale} {patch : Resolved → SchauderPatch}
    {ν α δ C D F : ℝ} {u f : OneForm}
    (h : ∀ b, F < b → BallSolution P patch ν α δ (C*b) (D*b) u f) :
    BallSolution P patch ν α δ (C*F) (D*F) u f := by
  have a := h _ (lt_add_one F)
  exact ⟨fun y => close_constant (C * ·) (by fun_prop) fun b hb => (h b hb).sup y,
    a.valid,fun y r hr => close_ball fun b hb => (h b hb).bound y r hr,a.equation⟩

end Ricci5.Kummer.RealGeometry
