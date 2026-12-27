import Ricci5.KummerComplexHodgeRows
import Ricci5.KummerVariableInterior
import Ricci5.EguchiHansonHodgeKernel

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The interior estimate for the unit Eguchi–Hanson Hodge operator at the
origin of an affine chart, on the exceptional sphere. The small radius is
chosen from the explicit metric, before the form and its residual. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder.Bolt
open CanonicalForm Wirtinger ChartCompactness

def unitInverse := EHMaximum.inverse 1 (by norm_num)
def coeff : Coefficients := fun k j i x =>
  ComplexChart.principal (fun m b => (unitInverse m b).val (ComplexChart.physical x)) k j i

theorem inverse_bolt : (fun m b => (unitInverse m b).val 0) = ![![(1:ℂ)/2,0],![0,2]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unitInverse,EHMaximum.inverse,EHMaximum.hinv,EHMaximum.qinv,EHMaximum.hfun_val,
      EHMaximum.Q,CapMetric.fibreSquare,CapMetric.weight]

theorem coeff_bolt (k j i : I) : coeff k j i 0=0 := by
  unfold coeff; rw [map_zero]; exact ComplexChart.principal_zero _ inverse_bolt k j i

private theorem cube_lipschitz (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ L : ℝ, 0≤L ∧ HolderOn f (closedBall 0 1) 1 L := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 0 M,le_max_left _ _,fun x hx y hy => ?_⟩
  rw [Real.rpow_one]
  exact ((convex_closedBall (0:E) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z) hM hy hx).trans
    (mul_le_mul_of_nonneg_right (le_max_right 0 M) (norm_nonneg _))

theorem coeff_lipschitz : ∃ L : ℝ, 0≤L ∧ ∀ k j i, HolderOn (coeff k j i) (closedBall 0 1) 1 L := by
  choose M hm h using fun k j i : I => cube_lipschitz (coeff k j i)
    (ComplexChart.principal_smooth unitInverse k j i)
  let L := ∑ k, ∑ j, ∑ i, M k j i
  have leL (k j i : I) : M k j i≤L :=
    ((Finset.single_le_sum (fun n _ => hm k j n) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun n _ => Finset.sum_nonneg fun a _ => hm k n a) (Finset.mem_univ j))).trans
      (Finset.single_le_sum (fun n _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => hm n b a) (Finset.mem_univ k))
  exact ⟨L,(hm 0 0 0).trans (leL 0 0 0),fun k j i p hp q hq =>
    (h k j i p hp q hq).trans (mul_le_mul_of_nonneg_right (leL k j i) (Real.rpow_nonneg (norm_nonneg _) _))⟩

def residual (w : C2 → C2) (k : I) (x : E) : ℝ :=
  let p := ComplexChart.physical x
  ComplexChart.realOutput (hodgeRows (fun i b => (unitInverse i b).val p) (fderiv ℝ w p)) k

theorem rows_eq {w : C2 → C2} {x : E} (hw : DifferentiableAt ℝ w (ComplexChart.physical x)) (k : I) :
    chartVariableRows coeff (ComplexChart.realForm w) k x=residual w k x :=
  ComplexChart.coordinate_rows_eq w x hw _ k

/-- All cubes in a fixed neighborhood of the chart origin, including cubes
with moving centers. The radius and the estimate are uniform over the patch. -/
theorem interior {α : ℝ} (ha : 0<α) (ha' : α<1) :
    ∃ r C : ℝ, 0<r ∧ 0<C ∧ ∀ (Ω : Set C2) (o : E) (w : C2 → C2) {R U J : ℝ},
      0<R → dist o 0+R≤r → 0≤U → 0≤J → IsOpen Ω → (∀ x∈closedBall o R, ComplexChart.physical x∈Ω) →
      ContDiffOn ℝ (⊤ : ℕ∞) w Ω →
      (∀ j x, x∈closedBall o R → |ComplexChart.realForm w j x|≤U) →
      (∀ k, HolderOn (residual w k) (closedBall o R) α J) →
      ∀ j i, ScaledBounds (chartGrad (ComplexChart.realForm w) j i) (closedBall o (R/2)) R α
        (C*(U+R^(1+α)*J)) := by
  obtain ⟨ε,C,he,hC,est⟩ := variable_interior ha ha'
  obtain ⟨L,hL,lip⟩ := coeff_lipschitz
  let r:=min 1 (ε/(2*(1+L)))
  have hpos : 0<2*(1+L) := by linarith
  have hr : 0<r := lt_min (by norm_num) (div_pos he hpos)
  have near : closedBall (0:E) r⊆closedBall 0 1 := closedBall_subset_closedBall (min_le_left _ _)
  have small := (le_div_iff₀ hpos).mp (min_le_right 1 (ε/(2*(1+L))))
  have eps : 2*(L*r)≤ε := by change r*(2*(1+L))≤ε at small; nlinarith
  have big := lipschitz_coefficients hr hL ha ha' coeff_bolt
    (fun k j i p hp q hq => lip k j i p (near hp) q (near hq))
  refine ⟨r,C,hr,hC,?_⟩
  intro Ω o w R U J hR hRr hU hJ ho inc hw hu hj
  have hR' : R≤r := by linarith [dist_nonneg (x:=o) (y:=(0:E))]
  have sub : closedBall o R⊆closedBall (0:E) r := by
    intro p hp; rw [mem_closedBall] at hp ⊢; linarith [dist_triangle p o (0:E)]
  apply est (ComplexChart.physical ⁻¹' Ω) o coeff (ComplexChart.realForm w)
    hR hU hJ (ho.preimage ComplexChart.physical.continuous) (fun x hx => inc x hx)
    (ComplexChart.realForm_smoothOn hw) (coefficientBounds_restrict hR.le hR' ha.le eps sub big) hu
  intro k p hp q hq
  have diff (x : E) (hx : x∈closedBall o R) : DifferentiableAt ℝ w (ComplexChart.physical x) :=
    ((hw _ (inc x hx)).contDiffAt (ho.mem_nhds (inc x hx))).differentiableAt (by simp)
  rw [rows_eq (diff p hp), rows_eq (diff q hq)]
  exact hj k p hp q hq

theorem residual_smooth (w : Vec) (k : I) (x : E) :
    residual (ChartCompactness.coordinates w) k x = ComplexChart.realOutput
      ((curl w).val (ComplexChart.physical x),(Wirtinger.gauge unitInverse w).val (ComplexChart.physical x)) k := by
  exact congrArg (fun v => ComplexChart.realOutput v k) (hodgeRows_smooth unitInverse w (ComplexChart.physical x))

theorem harmonic_residual {w : Vec} (h : EHMaximum.HodgeEquations 1 (by norm_num) w) (k : I) (x : E) :
    residual (ChartCompactness.coordinates w) k x=0 := by
  obtain ⟨hc,hg⟩ := EHMaximum.hodge_complex h
  rw [residual_smooth,hc,show Wirtinger.gauge unitInverse w=0 from hg]
  fin_cases k <;> norm_num [ComplexChart.realOutput]

end Ricci5.Kummer.Schauder.Bolt
