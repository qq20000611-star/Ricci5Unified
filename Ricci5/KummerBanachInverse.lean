import Ricci5.KummerWeightedSolver
import Ricci5.KummerPerturbInverse
import Ricci5.KummerApproximationComplete
import Ricci5.KummerTargetComplete

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A uniform pair of Banach spaces for the cut metric. The inhomogeneous
equation below is the chart equation on actual forms, with all its
regularity conditions. The source norm uses bounded smooth approximation. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open FlatHodge hiding OneForm

variable {P : BackgroundScale} {ν α δ C D : ℝ} {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}

theorem ExtendedInverse.perturb (L : ExtendedInverse P lo ha hb δ C D)
    (hc : 0 < C) (E : WeightedC2 P L.patch ν α δ →L[ℝ] ApproxSource P lo ha hb)
    (small : ‖E‖ * max C D ≤ 1/2) :
    ∃ H : ApproxSource P lo ha hb →L[ℝ] WeightedC2 P L.patch ν α δ,
      (∀ f u, ChartSolution P L.patch ν δ (WeightedC2.toForm u)
        (ApproxSource.toForm (f - E u)) ↔ u = H f) ∧
      ‖H‖ ≤ 2 * max C D ∧ ‖H - L.solver‖ ≤ 2 * (max C D)^2 * ‖E‖ := by
  obtain ⟨H,eq,b,d⟩ := InverseVariation.perturb_inverse L.solver E (L.solver_bound hc)
    (hc.le.trans (le_max_left _ _)) small
  exact ⟨H,fun f u => (L.solver_iff (f - E u) u).trans (eq f u),b,d⟩

/-- Uniform solvability and stability in the approximation norm.
The radii and constants are fixed before choosing a small background. -/
theorem cut_banach_inverse (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ ε δ B : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < B ∧
    ∀ P : BackgroundScale, SmallScale P ε →
    ∃ patch : Resolved → SchauderPatch,
      CompleteSpace (ApproxSource P lo ha hb) ∧ CompleteSpace (WeightedC2 P patch ν α δ) ∧
    ∃ G : ApproxSource P lo ha hb →L[ℝ] WeightedC2 P patch ν α δ,
      ‖G‖ ≤ B ∧ Injective G ∧
      (∀ f u, ChartSolution P patch ν δ (WeightedC2.toForm u)
        (ApproxSource.toForm f) ↔ u = G f) ∧
      (∀ b : Covector P, WeightedC2.toForm (G (ApproxSource.ofSmooth lo ha hb (rough P b))) =
        readForm b) ∧
      ∀ E : WeightedC2 P patch ν α δ →L[ℝ] ApproxSource P lo ha hb, ‖E‖ * B ≤ 1/2 →
      ∃ H : ApproxSource P lo ha hb →L[ℝ] WeightedC2 P patch ν α δ,
        (∀ f u, ChartSolution P patch ν δ (WeightedC2.toForm u)
          (ApproxSource.toForm (f - E u)) ↔ u = H f) ∧
        ‖H‖ ≤ 2*B ∧ ‖H - G‖ ≤ 2*B^2*‖E‖ := by
  obtain ⟨ε,d,c,k,he,hd,h1,hc,_,h⟩ := cut_extended_inverse lo hi ha hb
  refine ⟨ε,d,max c k,he,hd,h1,hc.trans_le (le_max_left _ _),?_⟩
  intro Q small
  obtain ⟨L⟩ := h Q small
  refine ⟨L.patch,inferInstance,WeightedC2.complete Q L.patch ν d ha,L.solver,
    L.solver_bound hc,L.solver_injective,L.solver_iff,?_,L.perturb hc⟩
  intro b
  rw [L.solver_smooth,L.left]

end Ricci5.Kummer.RealGeometry
