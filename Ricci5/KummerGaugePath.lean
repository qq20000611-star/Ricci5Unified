import Ricci5.KummerBanachInverse
import Ricci5.KummerPerturbSmooth

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Parameter derivatives on the actual weighted spaces. The operator
curve represents the additive variation of the rough Laplacian.
Identifying the variation for a geometric family and estimating its norm
are separate requirements. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open FlatHodge hiding OneForm

open InverseVariation
open scoped ContDiff
namespace ExtendedInverse
variable {P : BackgroundScale} {ν α δ C D : ℝ} {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}
    (L : ExtendedInverse P lo ha hb δ C D)

/-- A curve of classical solutions on fixed charts. -/
def path (E : ℝ → WeightedC2 P L.patch ν α δ →L[ℝ] ApproxSource P lo ha hb) (f : ℝ → ApproxSource P lo ha hb) (s : ℝ) : WeightedC2 P L.patch ν α δ :=
  perturbMap L.solver (E s) (f s)

variable {E : ℝ → WeightedC2 P L.patch ν α δ →L[ℝ] ApproxSource P lo ha hb} {f : ℝ → ApproxSource P lo ha hb} {s : ℝ}

theorem path_iff (hc : 0 < C) (he : ‖E s‖ * max C D ≤ 1/2) (u : WeightedC2 P L.patch ν α δ) :
    ChartSolution P L.patch ν δ (WeightedC2.toForm u) (ApproxSource.toForm (f s - E s u)) ↔
      u = L.path E f s := by
  have h := perturbMap_spec L.solver (E s) (L.solver_bound hc)
    (hc.le.trans (le_max_left _ _)) he
  exact (L.solver_iff _ u).trans (h.1 (f s) u)

theorem path_smooth (hc : 0 < C) (he : ‖E s‖ * max C D ≤ 1/2)
    {n : ℕ∞ω} (hE : ContDiffAt ℝ n E s) (hf : ContDiffAt ℝ n f s) :
    ContDiffAt ℝ n (L.path E f) s :=
  ((perturbMap_contDiffAt L.solver (E s) (L.solver_bound hc) he).comp s hE).clm_apply hf

variable {E' : WeightedC2 P L.patch ν α δ →L[ℝ] ApproxSource P lo ha hb} {f' : ApproxSource P lo ha hb}

theorem path_deriv (hc : 0 < C) (he : ‖E s‖ * max C D ≤ 1/2)
    (hE : HasDerivAt E E' s) (hf : HasDerivAt f f' s) :
    HasDerivAt (L.path E f)
      (perturbMap L.solver (E s) (f' - E' (L.path E f s))) s := by
  have a := (perturbMap_contDiffAt (n:=1) L.solver (E s) (L.solver_bound hc)
    he).differentiableAt one_ne_zero
  have d := (a.hasFDerivAt.comp_hasDerivAt s hE).clm_apply hf
  rw [perturbMap_fderiv L.solver (E s) (L.solver_bound hc) he E',
    neg_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,neg_add_eq_sub] at d
  rw [map_sub]
  exact d

/-- The differentiated equation and an explicit first variation bound. -/
theorem path_variation (hc : 0 < C) (he : ‖E s‖ * max C D ≤ 1/2)
    (hE : HasDerivAt E E' s) (hf : HasDerivAt f f' s) :
    let u := L.path E f s
    let v := deriv (L.path E f) s
    ChartSolution P L.patch ν δ (WeightedC2.toForm v)
      (ApproxSource.toForm (f' - E' u - E s v)) ∧
      ‖v‖ ≤ (2 * max C D) * (‖f'‖ + ‖E'‖ * (2 * max C D * ‖f s‖)) := by
  dsimp only
  rw [(L.path_deriv hc he hE hf).deriv]
  have nonneg : (0:ℝ) ≤ max C D := hc.le.trans (le_max_left C D)
  have H := perturbMap_spec L.solver (E s) (L.solver_bound hc) nonneg he
  refine ⟨(L.solver_iff _ _).mpr ((H.1 _ _).mpr rfl),?_⟩
  refine ((perturbMap L.solver (E s)).le_of_opNorm_le H.2.1 _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) nonneg)
  exact (norm_sub_le _ _).trans (add_le_add le_rfl ((E'.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((perturbMap L.solver (E s)).le_of_opNorm_le H.2.1 _)
      (norm_nonneg _))))

end ExtendedInverse
end Ricci5.Kummer.RealGeometry
