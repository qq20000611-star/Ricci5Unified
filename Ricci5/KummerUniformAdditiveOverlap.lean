import Ricci5.KummerAdditiveOverlap
import Ricci5.KummerAdditiveData

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The spatial neighbourhood is chosen before the area vector, the
direction and the correction. This order of quantifiers is important
when differentiating a transition formula in fixed charts. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {δ m ν α ρ : ℝ}

theorem PatchPair.interior {y z : Resolved} {F : E → E} {x : E}
    (tr : PatchPair P p y z F x) (hx : x ∈ ball (p y).center δ)
    (hy : F x ∈ ball (p z).center δ) :
    ∀ᶠ r in 𝓝 x, r ∈ ball (p y).center δ ∧ F r ∈ ball (p z).center δ ∧
      PatchPair P p y z F r := by
  obtain ⟨df,h⟩ := tr
  filter_upwards [isOpen_ball.mem_nhds hx,df.continuousAt.eventually (isOpen_ball.mem_nhds hy),
    df.eventually (by norm_num),eventually_eventually_nhds.mpr h] with r hr ht dr e
  exact ⟨hr,ht,dr,e⟩

def UniformAdditiveOverlap (m : ℝ) (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (ν α δ ρ : ℝ) : Prop :=
  ∀ y, ∀ x ∈ ball (p y).center δ, ∀ z F, F x ∈ ball (p z).center δ →
    PatchPair P p y z F x →
    ∀ᶠ r in 𝓝 x, ∀ u ∈ ball (0 : Tip → ℝ) ρ, ∀ h : Tip → ℝ,
      ∀ w : WeightedC2 P p ν α δ,
      jac F r *ᵥ additiveShift m u w y r = additiveShift m u w z (F r) ∧
      (p y).scale P ^ 2 • additiveHorizontal m u h w y r =
        (jac F r)ᵀ * ((p z).scale P ^ 2 • additiveHorizontal m u h w z (F r)) * jac F r

theorem uniform_additive_overlap (hm : 0 < m) (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (le : δ ≤ 1/4)
    (hits : ∀ u ∈ ball (0 : Tip → ℝ) ρ, ∀ t, additiveScales m P u t ∈ ball (1:ℝ) (1/2))
    (diff : ∀ u ∈ ball (0 : Tip → ℝ) ρ, DifferentiableAt ℝ (additiveFactor m P) u ∧
      DifferentiableAt ℝ (additiveScales m P) u) :
    UniformAdditiveOverlap m P p ν α δ ρ := by
  intro y x hx z F hy tr
  filter_upwards [tr.interior hx hy] with r hr
  intro u hu h w
  have near : ∀ᶠ v in 𝓝 u, ∀ t, additiveScales m P v t ∈ ball (1:ℝ) (1/2) :=
    by filter_upwards [isOpen_ball.mem_nhds hu] with v hv using hits v hv
  have law := additive_overlap_law hm sm valid hd le near (diff u hu).1 (diff u hu).2 h w
  exact (law y r hr.1 z F hr.2.1 hr.2.2).self_of_nhds

theorem UniformAdditiveOverlap.at_parameter (law : UniformAdditiveOverlap m P p ν α δ ρ)
    {u : Tip → ℝ} (hu : u ∈ ball (0 : Tip → ℝ) ρ) (h : Tip → ℝ)
    (w : WeightedC2 P p ν α δ) : AdditiveOverlapLaw m u h w := by
  intro y x hx z F hy tr
  exact (law y x hx z F hy tr).mono fun _ e => e u hu h w

end Ricci5.Kummer.RealGeometry
