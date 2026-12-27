import Ricci5.KummerExtendedInverse
import Ricci5.KummerTargetNorm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The target norm uses the weighted solution values and the actual
second derivative and Hölder tests. It is independent of the forcing.
The chart equation is exactly the graph of a bounded solution map. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open FlatHodge hiding OneForm

open Schauder.SecondOrder
variable {P : BackgroundScale} {ν α δ C D : ℝ} {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}

namespace ExtendedInverse
variable (L : ExtendedInverse P lo ha hb δ C D)

private theorem target_bound (f : ApproxSource P lo ha hb) :
    TargetBound P L.patch ν α δ (max C D * ‖f‖) (L.extend f) := by
  have h := L.solves f
  have left := mul_le_mul_of_nonneg_right (le_max_left C D) (norm_nonneg f)
  have right := mul_le_mul_of_nonneg_right (le_max_right C D) (norm_nonneg f)
  obtain ⟨p⟩ : Nonempty Resolved := inferInstance
  exact ⟨((size_nonneg _ _ _ p).trans (h.sup p)).trans left,
    fun y => (h.sup y).trans left,fun y r hr =>
      OnBall.mono (h.bound y r hr) (Subset.refl _) right⟩

/-- The codomain is specified entirely by tests on covectors. -/
def solver : ApproxSource P lo ha hb →L[ℝ] WeightedC2 P L.patch ν α δ :=
  let A : ApproxSource P lo ha hb →ₗ[ℝ] WeightedC2 P L.patch ν α δ := {
    toFun f := WeightedC2.ofBound (L.target_bound f)
    map_add' f g := by
      apply WeightedC2.toForm_injective P L.patch ν α δ
      rw [map_add WeightedC2.toForm]
      exact map_add L.extend f g
    map_smul' t f := by
      apply WeightedC2.toForm_injective P L.patch ν α δ
      rw [RingHom.id_apply,map_smul WeightedC2.toForm]
      exact map_smul L.extend t f }
  A.mkContinuous (max C D) fun f => WeightedC2.ofBound_norm_le (L.target_bound f)

@[simp] theorem solver_apply (f : ApproxSource P lo ha hb) :
    WeightedC2.toForm (L.solver f) = L.extend f := rfl

theorem solver_bound (hc : 0 < C) : ‖L.solver‖ ≤ max C D :=
  ContinuousLinearMap.opNorm_le_bound _ (hc.le.trans (le_max_left _ _))
    (fun f => WeightedC2.ofBound_norm_le (L.target_bound f))

theorem solver_injective : Injective L.solver := by
  intro f g h
  apply L.injective
  rw [← L.solver_apply,← L.solver_apply,h]

theorem solver_iff (f : ApproxSource P lo ha hb) (u : WeightedC2 P L.patch ν α δ) :
    ChartSolution P L.patch ν δ (WeightedC2.toForm u) (ApproxSource.toForm f) ↔
      u = L.solver f := by
  rw [L.iff_solution,← L.solver_apply]
  exact (WeightedC2.toForm_injective P L.patch ν α δ).eq_iff

theorem solver_smooth (f : Covector P) :
    WeightedC2.toForm (L.solver (ApproxSource.ofSmooth lo ha hb f)) =
      readForm (L.solve f) := L.smooth f

/-- Closedness in both norms, including limits of smooth pairs. -/
theorem closed_graph :
    IsClosed {z : ApproxSource P lo ha hb × WeightedC2 P L.patch ν α δ |
      ChartSolution P L.patch ν δ (WeightedC2.toForm z.2) (ApproxSource.toForm z.1)} := by
  simp_rw [L.solver_iff]
  exact isClosed_eq continuous_snd (L.solver.continuous.comp continuous_fst)

theorem stability_norm (hc : 0 < C) (f g : ApproxSource P lo ha hb) :
    ‖L.solver f - L.solver g‖ ≤ max C D * ‖f-g‖ := by
  rw [← map_sub]
  exact (L.solver.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (L.solver_bound hc) (norm_nonneg _))

end ExtendedInverse
end Ricci5.Kummer.RealGeometry
