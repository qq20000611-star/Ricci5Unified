import Ricci5.KummerEndpointInverse
import Ricci5.KummerChartLinear
import Ricci5.KummerTargetComplete

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The operator norm and the equation on the full Hölder test space.
No smooth approximating sequence occurs in either of the two norms. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric
open Schauder.SecondOrder
open Set Function

structure PhysicalSolver (P : BackgroundScale) (ν α δ B : ℝ) where
  patch : Resolved → SchauderPatch
  solve : TestSource P ν α →L[ℝ] WeightedC2 P patch ν α δ
  norm_le : ‖solve‖ ≤ B
  spec : ∀ (f : TestSource P ν α) (u : OneForm),
    ChartSolution P patch ν δ u (TestSource.toForm f) ↔
      u = WeightedC2.toForm (solve f)

variable {P : BackgroundScale} {ν α δ B C D : ℝ}

theorem cut_physical_solver (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ ε δ B : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < B ∧
    ∀ P : BackgroundScale, SmallScale P ε → Nonempty (PhysicalSolver P ν α δ B) := by
  obtain ⟨s,d,c,k,hs,hd,h1,hc,_,H⟩ := cut_uniform_test_inverse lo hi ha hb
  have pos := hc.trans_le (le_max_left c k)
  refine ⟨s,d,max c k,hs,hd,h1,pos,?_⟩
  intro P small
  obtain ⟨p,solve⟩ := H P small
  choose u sol un using fun f : TestSource P ν α => solve f.bound
  have b (f : TestSource P ν α) : TargetBound P p ν α d (max c k * ‖f‖) (u f) := by
    have left := mul_le_mul_of_nonneg_right (le_max_left c k) (norm_nonneg f)
    have right := mul_le_mul_of_nonneg_right (le_max_right c k) (norm_nonneg f)
    exact ⟨by positivity,fun y => ((sol f).sup y).trans left,
      fun y r hr => ((sol f).bound y r hr).mono (Subset.refl _) right⟩
  let T : TestSource P ν α →ₗ[ℝ] WeightedC2 P p ν α d := {
    toFun f := WeightedC2.ofBound (b f)
    map_add' f g := by
      apply WeightedC2.toForm_injective P p ν α d
      rw [map_add WeightedC2.toForm]
      change u (f+g) = u f + u g
      apply Eq.symm
      apply (un (f+g) _).mp
      rw [map_add]
      exact (sol f).classical.add (sol g).classical
    map_smul' t f := by
      apply WeightedC2.toForm_injective P p ν α d
      rw [RingHom.id_apply,map_smul WeightedC2.toForm]
      change u (t • f) = t • u f
      apply Eq.symm
      apply (un (t • f) _).mp
      rw [map_smul]
      exact (sol f).classical.smul t }
  have est (f) : ‖T f‖ ≤ max c k * ‖f‖ := WeightedC2.ofBound_norm_le (b f)
  exact ⟨⟨p,T.mkContinuous _ est,ContinuousLinearMap.opNorm_le_bound _ pos.le est,un⟩⟩

namespace PhysicalSolver
variable (L : PhysicalSolver P ν α δ B)

theorem solve_iff (f : TestSource P ν α) (u : WeightedC2 P L.patch ν α δ) :
    ChartSolution P L.patch ν δ (WeightedC2.toForm u) (TestSource.toForm f) ↔
      u = L.solve f := by
  rw [L.spec, (WeightedC2.toForm_injective P L.patch ν α δ).eq_iff]

theorem injective (hd : 0 < δ) : Injective L.solve := by
  intro f g e
  apply TestSource.toForm_injective P ν α
  exact ((L.solve_iff f _).mpr rfl).source_unique ((L.solve_iff g _).mpr e) hd

theorem stability (f g : TestSource P ν α) :
    ‖L.solve f - L.solve g‖ ≤ B * ‖f - g‖ := by
  rw [← map_sub]
  exact L.solve.le_of_opNorm_le L.norm_le _

end PhysicalSolver
end Ricci5.Kummer.RealGeometry
