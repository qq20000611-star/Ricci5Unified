import Ricci5.KummerPhysicalPerturbation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! First variation in the direct geometric spaces. In applications the
operator difference has to act between the two indicated spaces. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric
open Schauder.SecondOrder
open InverseVariation
open scoped ContDiff
namespace PhysicalSolver
variable {P : BackgroundScale} {ν α δ B : ℝ} (L : PhysicalSolver P ν α δ B)


def path (E : ℝ → WeightedC2 P L.patch ν α δ →L[ℝ] TestSource P ν α) (f : ℝ → TestSource P ν α) (t : ℝ) : WeightedC2 P L.patch ν α δ := L.perturbed (E t) (f t)

variable {E : ℝ → WeightedC2 P L.patch ν α δ →L[ℝ] TestSource P ν α} {f : ℝ → TestSource P ν α} {t : ℝ}
    {E' : WeightedC2 P L.patch ν α δ →L[ℝ] TestSource P ν α} {f' : TestSource P ν α}

theorem path_smooth (he : ‖E t‖ * B ≤ 1/2)
    {n : ℕ∞ω} (hE : ContDiffAt ℝ n E t) (hf : ContDiffAt ℝ n f t) :
    ContDiffAt ℝ n (L.path E f) t :=
  ((perturbMap_contDiffAt L.solve (E t) L.norm_le he).comp t hE).clm_apply hf

theorem path_deriv (he : ‖E t‖ * B ≤ 1/2)
    (hE : HasDerivAt E E' t) (hf : HasDerivAt f f' t) :
    HasDerivAt (L.path E f) (L.perturbed (E t) (f' - E' (L.path E f t))) t := by
  have a := (perturbMap_contDiffAt (n:=1) L.solve (E t) L.norm_le he).differentiableAt one_ne_zero
  have d := (a.hasFDerivAt.comp_hasDerivAt t hE).clm_apply hf
  rw [perturbMap_fderiv L.solve (E t) L.norm_le he E',
    neg_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,neg_add_eq_sub] at d
  rw [map_sub]
  exact d

theorem path_variation (he : ‖E t‖ * B ≤ 1/2)
    (hE : HasDerivAt E E' t) (hf : HasDerivAt f f' t) :
    let u := L.path E f t
    let v := deriv (L.path E f) t
    ChartSolution P L.patch ν δ (WeightedC2.toForm u)
      (TestSource.toForm (f t - E t u)) ∧
    ChartSolution P L.patch ν δ (WeightedC2.toForm v)
      (TestSource.toForm (f' - E' u - E t v)) ∧
      ‖v‖ ≤ 2*B * (‖f'‖ + ‖E'‖ * (2*B * ‖f t‖)) := by
  dsimp only
  rw [(L.path_deriv he hE hf).deriv]
  have bound := (L.perturbed_bound he).1
  refine ⟨(L.perturbed_iff he _ _).mpr rfl,(L.perturbed_iff he _ _).mpr rfl,?_⟩
  refine ((L.perturbed (E t)).le_of_opNorm_le bound _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) L.nonneg)
  exact (norm_sub_le _ _).trans (add_le_add le_rfl ((E'.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((L.perturbed (E t)).le_of_opNorm_le bound _)
      (norm_nonneg _))))

end PhysicalSolver
end Ricci5.Kummer.RealGeometry
