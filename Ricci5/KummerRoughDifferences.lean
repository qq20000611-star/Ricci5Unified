import Ricci5.FibreRoughDifference
import Ricci5.KummerRoughSmooth

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Subtraction for the actual lifted rough equations on any locally
regular Kummer geometry. The input and output are global one-forms. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm

open HodgeAffine

private theorem lift_difference (u v : OneForm) (b : Tip) (s : Bool) (q : C2) :
    inLift (u-v) b s q=inLift u b s q-inLift v b s q := by
  simp only [inLift,FibreWeight.coefficients,representative_sub,ContinuousLinearMap.comp_apply,covMap_apply,covPair]
  apply Prod.ext <;> dsimp <;> ring

theorem coeff_sub (v w : C2) : coeff (v-w) = coeff v - coeff w := by
  funext j
  fin_cases j <;> simp [coeff] <;> ring

theorem original_sub (v w : OneForm) (b : Tip) (i : Bool) :
    CapBlowup.original (v-w) b i = CapBlowup.original v b i - CapBlowup.original w b i := by
  funext x
  simp only [CapBlowup.original,asReal,representative_sub,coeff_sub,Pi.sub_apply]

theorem lifted_sub (v w : OneForm) (b : Tip) :
    lifted (v-w) b = lifted v b - lifted w b := by
  funext x
  simp only [lifted,lift_difference,coeff_sub,Pi.sub_apply]

theorem cover_sub (v w : OneForm) : onCover (v-w) = onCover v - onCover w := by
  funext x
  simp only [onCover,onTorus,torusCoeffs,representative_sub,coeff_sub,Pi.sub_apply]

structure RegularGeometry (D : Geometry) : Prop where
  cap : ∀ b i (q : affineDomain), RegularAt (D.cap b i) (coord q.val)
  cone : ∀ b x, x≠0 → Hopf.mass x<coreRadius^2 → RegularAt (D.cone b) x
  outer : ∀ x (hr : quotientPoint (wrap x) ∈ regular),
    windowParam (wrap x) (center (wrap x) hr) ∈ exterior D.scale.S → RegularAt D.flat x

theorem Equations.sub {D : Geometry} {v w f g : OneForm}
    (ev : Equations D v f) (ew : Equations D w g) (h : RegularGeometry D)
    (sv : SmoothInCharts v) (sw : SmoothInCharts w) :
    Equations D (v-w) (f-g) := by
  refine ⟨⟨ev.cap.metric,?_⟩,⟨ev.cone.metric,?_⟩,⟨ev.exterior.metric,?_⟩⟩
  · intro b i q
    rw [original_sub,rough_one_difference (h.cap b i q) (original_c2 sv b i q)
      (original_c2 sw b i q),ev.cap.equation,ew.cap.equation,original_sub,Pi.sub_apply]
  · intro b x hx hr
    rw [lifted_sub,rough_one_difference (h.cone b x hx hr) (lifted_c2 sv b hx hr)
      (lifted_c2 sw b hx hr),ev.cone.equation _ _ hx hr,ew.cone.equation _ _ hx hr,
      lifted_sub,Pi.sub_apply]
  · intro x reg ext
    rw [cover_sub,rough_one_difference (h.outer x reg ext) (cover_c2 sv reg)
      (cover_c2 sw reg),ev.exterior.equation _ reg ext,ew.exterior.equation _ reg ext,
      cover_sub,Pi.sub_apply]

end Physical
end Ricci5.Kummer.Concentration
