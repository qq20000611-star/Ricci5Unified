import Ricci5.KummerPolarMatrix

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The three real metrics used in the blow-up argument represent
one and the same Kummer background on the resolved surface. -/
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
open MetricBounds
namespace CutMetric
open HodgeAffine
variable {P : BackgroundScale} {b : Tip} {i : Bool}

open Annular

def annulus (P : BackgroundScale) (x : E) : Mat := polar (Forms.coneEnergy P (coord.symm x))

def geometry (P : BackgroundScale) : Geometry :=
  ⟨P,P.energy,fun _ _ => CapBlowup.background P,fun _ => annulus P,FlatCone.flatMetric 1⟩

theorem cap_polar (P : BackgroundScale) (z : C2) :
    CapBlowup.background P (coord z) = polar (backgroundEnergy P.a P.S z) := by
  have h : ∀ v, backgroundEnergy P.a P.S z v =
      (metricFrame P.a P.S z).square (ContinuousLinearMap.id ℂ C2 v) := fun _ => rfl
  ext k l
  rw [polar_entry h]
  simp only [CapBlowup.background,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearMap.id_apply]

theorem cap_value (P : BackgroundScale) (b : Tip) (i : Bool) (q : affineDomain) (v : C2) :
    P.energy (chartParam b i q) (capTangent b i q v) = backgroundEnergy P.a P.S q.val v := by
  let F := (ChartIndex.cap b i).atParam q
  refine (P.energy_in_frame F (mem_univ _) (F.components.symm v)).trans ?_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem cap_represents (P : BackgroundScale) (b : Tip) (i : Bool) (q : affineDomain) :
    Represents P.energy (capTangent b i q) (CapBlowup.background P (coord q.val)) := by
  rw [cap_polar]
  have h : ∀ v, backgroundEnergy P.a P.S q.val v =
      (metricFrame P.a P.S q.val).square (ContinuousLinearMap.id ℂ C2 v) := fun _ => rfl
  refine ⟨polar_pos h (fun v hv => chart_positive P.ha P.hS cutoffDerivativeBound_spec.1
    cutoffDerivativeBound_spec.2 P.small (.cap b i) q.val hv),?_⟩
  intro v
  rw [polar_value h,ContinuousLinearEquiv.symm_apply_apply,cap_value]

theorem cone_represents (P : BackgroundScale) (b : Tip) (i : Bool)
    (q : affineDomain) (z : C2) (hl : lead i z≠0) (he : encodeFlat i z = q.val) :
    Represents P.energy (coneTangent b i q z) (annulus P (coord z)) := by
  let B := fderiv ℂ (encodeFlat i) z
  have h : ∀ v, Forms.coneEnergy P z v = (metricFrame P.a P.S q.val).square (B v) := by
    intro v
    rw [← Forms.encode_energy P i hl,he]
    rfl
  have inj : Injective B :=
    (LinearMap.injective_iff_surjective (f:=B.toLinearMap)).mpr (encode_surjective i hl)
  rw [annulus,ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨polar_pos h ?_,?_⟩
  · intro v hv
    rw [h]
    exact chart_positive P.ha P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2
      P.small (.cap b i) q.val (show B v ≠ 0 from fun e => hv (inj (e.trans (map_zero B).symm)))
  · intro v
    rw [polar_value h,ContinuousLinearEquiv.symm_apply_apply,h]
    exact (cap_value P b i q (B v)).symm

theorem dot_flat (x : E) : flatNorm (coord.symm x) = x ⬝ᵥ x := by
  change flatNorm (complexCoordinates x) = _
  rw [flat_mass,dotProduct,Fin.sum_univ_four,Hopf.mass]
  ring

theorem polar_flat : polar flatNorm = 1 := by
  ext j k
  rw [polar,← map_add,dot_flat,dot_flat,dot_flat,dotProduct_add,add_dotProduct,add_dotProduct]
  by_cases h : j=k
  · subst k; norm_num [ax]
  · simp [ax,h,Ne.symm h]

theorem outer_represents (P : BackgroundScale) (t : Torus) (q : windowDomain t)
    (hx : windowParam t q ∈ exterior P.S) :
    Represents P.energy (windowTangent t q) 1 := by
  refine ⟨Matrix.PosDef.one,?_⟩
  intro v
  let F := (ChartIndex.window t).atParam q
  rw [Matrix.one_mulVec,← dot_flat,ContinuousLinearEquiv.symm_apply_apply]
  refine Eq.symm ((P.energy_in_frame F hx (F.components.symm v)).trans ?_)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
