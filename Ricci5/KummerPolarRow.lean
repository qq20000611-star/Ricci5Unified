import Ricci5.KummerPolarDomination

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Integrability at the bolt and the one-patch energy comparison follow by product domination. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


open Ricci5.EguchiHanson EHBolt

variable {M : IndependentMarking} {β : SmoothPotentialTriple} {p : Labels} {s : Tip → Bool}

theorem cost_one_patch (h : M.Realizes p s) (loc : M.LocalTangential β) {A : ℝ} (ha : 0 < A)
    (b : Tip) (j : Fin 3) :
    Integrable (fun r => M.regularRadii.indicator (M.capCost β A) ((b,j),r)) volume ∧
    (∫ r, M.regularRadii.indicator (M.capCost β A) ((b,j),r)) ≤
      ∫ y in corePatch b (M.tip b).scale.S, M.weightedRow β A j y ∂flatMeasure := by
  let P := (M.tip b).scale
  let F := M.weightedRow β A j
  let μ := volume.restrict (radiiCell P.a P.S)
  let ν := volume.restrict Link.box
  let f := (regularBox P).indicator (polarCost P b (β.val j) A)
  let g := polarDensity P.a (F ∘ northInv b)
  let t := split_restrict P.a P.S
  obtain ⟨hg,eg⟩ := patch_affine P b (row_int h ha β j)
  have hw : MeasurePreserving windowLinear volume windowHaar :=
    ⟨windowLinear.continuous.measurable,rfl⟩
  have emb := windowLinear.toHomeomorph.measurableEmbedding
  have hp := (hw.restrict_preimage_emb emb (affineCell P.S)).integrable_comp_of_integrable hg
  obtain ⟨hd,ed⟩ := polar_change P.ha P.hS (F ∘ northInv b) hp
  have ig : Integrable (fun z => 1/2 * g (splitEuler.symm z)) (μ.prod ν) :=
    (t.integrable_comp_of_integrable hd).const_mul _
  have bound : ∀ᵐ z ∂μ.prod ν, ‖f z‖ ≤ 1/2 * g (splitEuler.symm z) := by
    have hr : ∀ᵐ z ∂μ.prod ν, z.1 ∈ radiiCell P.a P.S :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (radial_cell_meas _ _))
    have hz : ∀ᵐ z ∂μ.prod ν, z.2.1 ∈ Ioo (0:ℝ) Real.pi :=
      Measure.quasiMeasurePreserving_snd.ae ae_regular_angle
    filter_upwards [hr,hz] with z hr hz
    have mem : z ∈ regularBox P := ⟨hr,hz⟩
    unfold f
    rw [indicator_of_mem mem,show splitEuler.symm z = coords z.1 z.2 from split_coords _ _]
    exact cost_bound loc ha b j _ _ mem
  have fi : Integrable f (μ.prod ν) :=
    ig.mono' (measured_cost P b (β.property j) A).aestronglyMeasurable bound
  let u := fun r => M.regularRadii.indicator (M.capCost β A) ((b,j),r)
  have eq : u = fun r => ∫ z, f (r,z) ∂ν := funext (cost_slice M β A b j)
  have ui : Integrable u μ := eq.symm ▸ fi.integral_prod_left
  have eu : (radiiCell P.a P.S).indicator u = u := by
    funext r
    by_cases hr : r ∈ radiiCell P.a P.S
    · exact indicator_of_mem hr _
    · rw [indicator_of_notMem hr]
      exact (indicator_of_notMem (show ((b,j),r) ∉ M.regularRadii from hr) (M.capCost β A)).symm
  have ia := (integrable_indicator_iff (radial_cell_meas P.a P.S) (μ := volume) (f := u)).mpr ui
  rw [eu] at ia
  refine ⟨ia,?_⟩
  change (∫ r, u r) ≤ _
  rw [← eu,integral_indicator (radial_cell_meas _ _),eq,← integral_prod f fi]
  refine (integral_mono_ae fi ig (bound.mono fun z hz => (le_abs_self _).trans hz)).trans_eq ?_
  rw [integral_const_mul,eg,← hw.setIntegral_preimage_emb emb]
  exact congrArg (fun x : ℝ => 1/2*x)
    ((t.integral_comp splitEuler.symm.measurableEmbedding g).trans ed.symm)

end Ricci5.Kummer.Forms.IndependentMarking
