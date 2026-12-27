import Ricci5.KummerPhysicalSolver
import Ricci5.KummerPerturbSmooth

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A single smallness threshold on the actual geometric norms.
The comparison estimate allows both the right-hand side and the
additive operator to vary, with no smoothness hypotheses. -/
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


def perturbed (E : WeightedC2 P L.patch ν α δ →L[ℝ] TestSource P ν α) : TestSource P ν α →L[ℝ] WeightedC2 P L.patch ν α δ := perturbMap L.solve E

include L in
theorem nonneg : 0 ≤ B := (norm_nonneg _).trans L.norm_le

variable {E H : WeightedC2 P L.patch ν α δ →L[ℝ] TestSource P ν α}

theorem perturbed_iff (small : ‖E‖ * B ≤ 1/2) (f : TestSource P ν α) (u : WeightedC2 P L.patch ν α δ) :
    ChartSolution P L.patch ν δ (WeightedC2.toForm u) (TestSource.toForm (f - E u)) ↔
      u = L.perturbed E f :=
  (L.solve_iff _ _).trans ((perturbMap_spec L.solve E L.norm_le L.nonneg small).1 f u)

theorem perturbed_bound (small : ‖E‖ * B ≤ 1/2) :
    ‖L.perturbed E‖ ≤ 2*B ∧ ‖L.perturbed E - L.solve‖ ≤ 2*B^2*‖E‖ :=
  (perturbMap_spec L.solve E L.norm_le L.nonneg small).2

theorem perturbed_eq (small : ‖E‖ * B ≤ 1/2) (f : TestSource P ν α) :
    L.perturbed E f = L.solve (f - E (L.perturbed E f)) :=
  ((perturbMap_spec L.solve E L.norm_le L.nonneg small).1 f _).mpr rfl

theorem residual (small : ‖E‖ * B ≤ 1/2) {f : TestSource P ν α} {u : WeightedC2 P L.patch ν α δ}
    (eq : u = L.solve (f - E u)) :
    ‖u‖ ≤ 2*B * ‖f‖ := by
  have e := ((perturbMap_spec L.solve E L.norm_le L.nonneg small).1 f u).mp eq
  rw [e]
  exact (L.perturbed E).le_of_opNorm_le (L.perturbed_bound small).1 f

theorem difference (small : ‖E‖ * B ≤ 1/2) (small' : ‖H‖ * B ≤ 1/2) (f g : TestSource P ν α) :
    ‖L.perturbed E f - L.perturbed H g‖ ≤
      2*B * (‖f - g‖ + ‖E - H‖ * (2*B * ‖g‖)) := by
  have b := L.nonneg
  let u := L.perturbed E f
  let v := L.perturbed H g
  have a : u - v = L.solve (f - g - (E - H) v - E (u - v)) := by
    have ev : f - g - (E - H) v - E (u - v) = f - E u - (g - H v) := by
      rw [sub_apply,map_sub]
      abel
    rw [ev,map_sub,← L.perturbed_eq small,← L.perturbed_eq small']
  refine (L.residual small a).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (((E - H).le_opNorm v).trans
    (mul_le_mul_of_nonneg_left ((L.perturbed H).le_of_opNorm_le (L.perturbed_bound small').1 g)
      (norm_nonneg _))))

theorem perturbation_lipschitz (small : ‖E‖ * B ≤ 1/2) (small' : ‖H‖ * B ≤ 1/2) :
    ‖L.perturbed E - L.perturbed H‖ ≤ 4 * B^2 * ‖E - H‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [sub_apply]
  have est := L.difference small small' f f
  rw [sub_self,norm_zero,zero_add] at est
  exact est.trans_eq (by ring)

end PhysicalSolver
end Ricci5.Kummer.RealGeometry
