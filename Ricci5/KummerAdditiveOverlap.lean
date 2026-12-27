import Ricci5.KummerAdditiveFieldPair
import Ricci5.KummerAdditiveRateChange

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Descent of both fields for the sixteen independent area parameters.
The transition is fixed before choosing the parameter and the direction.
The first assertion supplies a genuine transition into a centered chart.
The second applies to every interior transition respecting covector tests. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {δ m ν α : ℝ}

def PatchPair (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (y z : Resolved) (F : E → E) (x : E) : Prop :=
  ContDiffAt ℝ 3 F x ∧
    ∀ᶠ r in 𝓝 x, ∀ f v, (p y).read P 1 f r ⬝ᵥ v =
      (p z).read P 1 f (F r) ⬝ᵥ fderiv ℝ F r v

def AdditiveOverlapLaw (m : ℝ) (u h : Tip → ℝ) (w : WeightedC2 P p ν α δ) : Prop :=
  ∀ y, ∀ x ∈ ball (p y).center δ, ∀ z F, F x ∈ ball (p z).center δ →
    PatchPair P p y z F x →
    ∀ᶠ r in 𝓝 x, jac F r *ᵥ additiveShift m u w y r = additiveShift m u w z (F r) ∧
      (p y).scale P ^ 2 • additiveHorizontal m u h w y r =
        (jac F r)ᵀ * ((p z).scale P ^ 2 • additiveHorizontal m u h w z (F r)) * jac F r

theorem patch_pair_exists (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) :
    ∃ z F, F x = (p z).center ∧ PatchPair P p y z F x := by
  obtain ⟨z,F,e,d,t,_⟩ := area_vector_change (S:=∅) valid hd (by simp) y x hx
  exact ⟨z,F,e,d,t⟩

set_option maxHeartbeats 2400000 in
theorem additive_overlap_law {u : Tip → ℝ} (hm : 0 < m) (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (le : δ ≤ 1/4)
    (hits : ∀ᶠ v in 𝓝 u, ∀ t, additiveScales m P v t ∈ ball (1:ℝ) (1/2))
    (dc : DifferentiableAt ℝ (additiveFactor m P) u)
    (ds : DifferentiableAt ℝ (additiveScales m P) u) (h : Tip → ℝ)
    (w : WeightedC2 P p ν α δ) : AdditiveOverlapLaw m u h w := by
  intro y x hx z F hy tr
  obtain ⟨dF,pair⟩ := tr
  have met := additive_metric_pair (m:=m) sm valid hd le hx hy dF pair
  filter_upwards [isOpen_ball.mem_nhds hx,dF.continuousAt.eventually (isOpen_ball.mem_nhds hy),
    dF.eventually (by norm_num),eventually_eventually_nhds.mpr pair,met] with r hr hr' df pr e
  obtain ⟨vec,lie⟩ := additive_field_pair hm sm valid hd le hits.self_of_nhds w hr hr' df pr
  have rate := additive_rate_change sm valid le hits.self_of_nhds dc ds h hr hr'
    (hits.mono fun v hv => e v hv)
  refine ⟨vec,?_⟩
  simp only [additiveHorizontal,Pi.sub_apply,smul_sub,Matrix.mul_sub,Matrix.sub_mul]
  exact congrArg₂ (· - ·) rate lie

end Ricci5.Kummer.RealGeometry
