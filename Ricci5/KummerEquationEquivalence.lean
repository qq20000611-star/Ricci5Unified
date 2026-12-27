import Ricci5.KummerMetricSolver
import Ricci5.KummerCenterLocal
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniqueness of the source is detected at the centers of the valid
patches. An a priori forward bound then makes the solution map an
equivalence, with the prescribed bound on its inverse. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric

theorem equation_equivalence {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ C : ℝ} {m : ChartMetrics} (valid : ∀ y, (p y).valid P y δ)
    (hd : 0 < δ) (hC : 0 ≤ C)
    (T : TestSource P ν α →L[ℝ] WeightedC2 P p ν α δ)
    (spec : ∀ f u, MetricEquation m u f ↔ u = T f)
    (image : ∀ u : WeightedC2 P p ν α δ, ∃ f : TestSource P ν α,
      MetricEquation m u f ∧ ‖f‖ ≤ C*‖u‖) :
    ∃ U : TestSource P ν α ≃L[ℝ] WeightedC2 P p ν α δ,
      U.toContinuousLinearMap = T ∧ ‖U.symm.toContinuousLinearMap‖ ≤ C := by
  have bij : Function.Bijective T := by
    constructor
    · intro f g eq
      have hf := (spec f (T f)).mpr rfl
      have hg := (spec g (T f)).mpr eq
      apply TestSource.toForm_injective P ν α
      funext y
      apply (patch_read_center_iff (valid y) hd (ν+2) _ _).mp
      exact (hf y _ (mem_ball_self hd)).symm.trans (hg y _ (mem_ball_self hd))
    · intro u
      obtain ⟨f,hf,_⟩ := image u
      exact ⟨f,((spec f u).mp hf).symm⟩
  let e := LinearEquiv.ofBijective T.toLinearMap bij
  have bound (u : WeightedC2 P p ν α δ) : ‖e.symm u‖ ≤ C*‖u‖ := by
    obtain ⟨f,hf,b⟩ := image u
    have eq : u = e f := (spec f u).mp hf
    rwa [show e.symm u = f from e.symm_apply_eq.mpr eq]
  let U := e.toContinuousLinearEquivOfBounds ‖T‖ C (fun f => T.le_opNorm f) bound
  exact ⟨U,rfl,U.symm.toContinuousLinearMap.opNorm_le_bound hC bound⟩

end Ricci5.Kummer.RealGeometry
