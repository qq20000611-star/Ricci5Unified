import Ricci5.KummerRelativeMetric
import Ricci5.KummerSiteLinear
import Ricci5.KummerRoughSites

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On a cap the physical parametrization uses the fixed dilation of P
while the metric is that of Q. Multiplication by P.a² undoes exactly
the scalar normalization in the rescaled matrix. -/
noncomputable section
open Set Metric Matrix Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Ricci5.LocalMetric.ShiftedSlice.DiagonalChart

theorem area_cap_site {P Q : BackgroundScale} {δ : ℝ} {y : Resolved}
    {b : Tip} {i : Bool} {z : C2} {x : R} (valid : (SchauderPatch.cap b i z).valid P y δ)
    (hx : x ∈ ball (coord z) δ)
    (pos : ∀ᶠ t in 𝓝 x, (areaMatrix P Q (.cap b i z) t).PosDef) :
    Nonempty (RoughSite Q (fun t => P.a^2 • areaMatrix P Q (.cap b i z) t)
      (fun f => (SchauderPatch.cap b i z).read P 1 f) x) := by
  let L := changeOfBasis (CapBlowup.stretch_ne P.ha)
  have inside := valid.2.2 (ball_subset_closedBall hx)
  let q : affineDomain := ⟨CapHodgeScale.linear P.a (coord.symm x),inside.1⟩
  have atQ : coord q.val = L x := by
    change coord (CapHodgeScale.linear P.a (coord.symm x)) = _
    rw [CapBlowup.coord_dilate,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have site : RoughSite Q (CapBlowup.background Q) (fun f => CapBlowup.original f b i) (L x) := by
    rw [← atQ]
    exact capSite Q b i q
  refine RoughSite.linear L site (pos.mono fun _ h => h.smul (sq_pos_of_pos P.ha)) ?_ ?_
  · intro t v
    change v ⬝ᵥ ((P.a^2 • CapBlowup.rescale P (CapBlowup.background Q) t) *ᵥ v) =
      point (CapBlowup.stretch P.a) v ⬝ᵥ
        (CapBlowup.background Q (point (CapBlowup.stretch P.a) t) *ᵥ
          point (CapBlowup.stretch P.a) v)
    simp only [CapBlowup.rescale,metric,congruence,Matrix.mulVec,dotProduct,Matrix.smul_apply,
      Matrix.of_apply,smul_eq_mul,point,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    field_simp [P.ha.ne']
  · intro f t v
    rw [SchauderPatch.read,CapBlowup.normalized]
    change form (CapBlowup.stretch P.a) (P.a ^ ((1:ℝ)-1)) (CapBlowup.original f b i) t ⬝ᵥ v =
      CapBlowup.original f b i (point (CapBlowup.stretch P.a) t) ⬝ᵥ
        point (CapBlowup.stretch P.a) v
    simp only [sub_self,Real.rpow_zero,form,one_mul,dotProduct,point]
    exact Finset.sum_congr rfl fun _ _ => by ring

end Ricci5.Kummer.RealGeometry
