import Ricci5.KummerPhysicalMetricTests

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Differentiating the identity with a lowered first index avoids
every derivative of the inverse metric in the resulting formula. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
namespace MetricBounds
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {m : MetricField} {α t L : ℝ} {S : Set E} {p x : E}


def lowerChange (m : MetricField) (k i j : I) (y : E) :=
  D (fun z => m z j k) i y + D (fun z => m z i k) j y - D (fun z => m z i j) k y

theorem lowerChange_deriv (reg : RegularAt m x) (k i j a : I) :
    D (lowerChange m k i j) a x =
      D (D (fun z => m z j k) i) a x + D (D (fun z => m z i k) j) a x -
      D (D (fun z => m z i j) k) a x := by
  have h := SpatialJet.partial_differentiable (reg.smooth j k) i
  have r := SpatialJet.partial_differentiable (reg.smooth i k) j
  have q := SpatialJet.partial_differentiable (reg.smooth i j) k
  exact congrArg (fun A : E →L[ℝ] ℝ => A (Pi.single a 1))
    ((h.hasFDerivAt.add r.hasFDerivAt).sub q.hasFDerivAt).fderiv

theorem lower_deriv (reg : RegularAt m x) (k i j a : I) :
    (1/2:ℝ) * D (lowerChange m k i j) a x -
      ∑ l, D (fun z => m z k l) a x * Γ m x l i j =
      ∑ l, m x k l * D (fun z => Γ m z l i j) a x := by
  have eq : (fun z => (1/2:ℝ) * lowerChange m k i j z) =ᶠ[𝓝 x]
      (fun z => ∑ l, m z k l * Γ m z l i j) :=
    reg.positive.mono fun _ hy => (lower_gamma hy k i j).symm
  have e := partial_germ_eq eq a
  have dg (l : I) := (reg.smooth k l).differentiableAt (by norm_num)
  have dl : DifferentiableAt ℝ (lowerChange m k i j) x :=
    ((SpatialJet.partial_differentiable (reg.smooth j k) i).add
      (SpatialJet.partial_differentiable (reg.smooth i k) j)).sub
      (SpatialJet.partial_differentiable (reg.smooth i j) k)
  rw [partial_mul_at (differentiableAt_const _) dl,partialDeriv_const,zero_mul,zero_add,
    partial_sum_at (f:=fun l z => m z k l * Γ m z l i j)
      (fun l => (dg l).mul (gamma_diff reg l i j))] at e
  simp_rw [partial_mul_at (dg _) (gamma_diff reg _ i j),Finset.sum_add_distrib] at e
  exact sub_eq_of_eq_add' e

theorem raised_deriv (reg : RegularAt m x) (l i j a : I) :
    D (fun z => Γ m z l i j) a x =
      ∑ k, (m x)⁻¹ l k * ((1/2:ℝ) * D (lowerChange m k i j) a x -
        ∑ b, D (fun z => m z k b) a x * Γ m x b i j) := by
  simp_rw [lower_deriv reg]
  change _ = ((m x)⁻¹ *ᵥ (m x *ᵥ (fun k => D (fun z => Γ m z k i j) a x))) l
  rw [Matrix.mulVec_mulVec,(m x).nonsing_inv_mul (isUnit_iff_ne_zero.mpr reg.at_point.det_pos.ne'),
    Matrix.one_mulVec]

end MetricBounds
end Physical
end Ricci5.Kummer.Concentration
