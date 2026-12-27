import Ricci5.KummerCoreArithmetic
import Ricci5.KummerHarmonicMoments
import Ricci5.KummerGaugeWeight
import Ricci5.KummerCapacityCharts
import Ricci5.KummerFlatRoughLength
import Ricci5.KummerResolutionMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The four-dimensional integrable majorant for the moment equations.
The majorant is independent of the scale and of all the relative periods. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 450000
open Metric Hopf FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_pow)
open private cover cover_preserves from Ricci5.KummerGlobalVolume

theorem torus_singular_integrable {β : ℝ} (hb : β < 4) :
    Integrable (fun t : Torus => ‖t‖ ^ (-β)) volume := by
  have d : Module.finrank ℝ Source = 4 := by simp [Source]
  have hi : LocallyIntegrable (fun v : Source => ‖v‖ ^ (-β)) volume := by
    apply locallyIntegrable_of_norm_le_rpow (C:=1) (α:=β) (by rw [d]; decide)
      (by rw [d]; norm_num; exact hb)
    · filter_upwards with v
      simp [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg v) (-β))]
    · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  have sub : unitCell ⊆ closedBall (0:Source) 1 := by
    intro v hv
    rw [mem_closedBall_zero_iff]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    have e : -(1/2:ℝ)<v i ∧ v i≤1/2 := hv i (mem_univ i)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [e.1],by linarith [e.2]⟩
  have hm : AEStronglyMeasurable (fun t : Torus => ‖t‖ ^ (-β)) volume :=
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  rw [← basis_preserves.map_eq] at hm ⊢
  rw [integrable_map_measure hm basis_preserves.measurable.aemeasurable]
  refine ((hi.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set sub).integrable.congr ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc))] with v hv
  have e : ‖basisWrap v‖ = ‖v‖ := by
    refine le_antisymm (norm_basisWrap _) ?_
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    have h : -(1/2:ℝ) < v i ∧ v i ≤ 1/2 := hv i (mem_univ i)
    have he : ‖basisWrap v i‖ = |v i| := (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
      (by simpa using abs_le.mpr ⟨h.1.le,h.2⟩)
    rw [Real.norm_eq_abs,← he]
    exact norm_le_pi_norm _ _
  simp only [comp_apply,e]

theorem radius_controls_tip {t : Torus} (b : Tip) (a : ℝ)
    (ht : ‖halfPeriod b+t‖ ≤ gateRadius/2) :
    (‖halfPeriod b+t‖/shapeBound)^4 ≤ fourth a (cover t) := by
  let x := halfPeriod b+t
  have hc : radius b (blowdown (cover t)) ≤ gateRadius :=
    ht.trans (by core_bound)
  have small : ‖x‖ ≤ 1/4 := ht.trans (by core_bound)
  have h : ‖x‖ / shapeBound ≤ Real.sqrt (denomAt x) := by
    have b := (div_le_iff₀ shape_pos).mpr ((FlatHodge.norm_centered_quarter small).trans_eq (mul_comm _ _))
    refine b.trans ?_
    exact (FlatCone.norm_le_mass _).trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (le_max_left _ _)))
  have e := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) shape_pos.le) h 4
  rw [pow_mul (Real.sqrt _) 2 2,Real.sq_sqrt (denomAt_nonneg x)] at e
  rw [fourth,base_near b hc]
  exact e.trans (le_add_of_nonneg_left (by positivity : 0 ≤ a^4))

theorem common_weight_majorant {β : ℝ} (hp : 0 < β) (hb : β < 4) :
    ∃ g : Torus → ℝ, Integrable g volume ∧ (∀ t, 0 ≤ g t) ∧
      ∀ᵐ t ∂volume, ∀ a ∈ Ioc (0:ℝ) 1, radiusAt a (cover t) ^ (-β) ≤ g t := by
  obtain ⟨l,_,hl,_,est⟩ := outer_fourth_bounds (S:=1) one_pos
  let f (b : Tip) (t : Torus) := (‖halfPeriod b+t‖/shapeBound) ^ (-β)
  have hi (b : Tip) (_ : b ∈ Finset.univ) : Integrable (f b) volume := by
    have eq : f b = fun t => ‖halfPeriod b+t‖ ^ (-β) / shapeBound ^ (-β) :=
      funext fun t => Real.div_rpow (norm_nonneg _) shape_pos.le (-β)
    rw [eq]
    exact ((measurePreserving_add_left volume (halfPeriod b)).integrable_comp_of_integrable
      (torus_singular_integrable hb)).div_const _
  have nn (b : Tip) (t : Torus) : 0 ≤ f b t :=
    Real.rpow_nonneg (div_nonneg (norm_nonneg _) shape_pos.le) _
  have lp : 0 ≤ l ^ (-β/4) := Real.rpow_nonneg hl.le _
  refine ⟨fun t => l ^ (-β/4) + ∑ b, f b t,
    (integrable_const _).add (integrable_finsetSum _ hi),fun t =>
    add_nonneg lp (Finset.sum_nonneg fun b _ => nn b t),?_⟩
  let : NullSingletonClass (volume : Measure Torus) := torus_volume_noAtoms
  have nz (b : Tip) : ∀ᵐ t ∂(volume : Measure Torus), halfPeriod b+t ≠ 0 := by
    have h : ∀ᵐ t ∂(volume : Measure Torus), t ≠ -halfPeriod b := by simp [ae_iff]
    exact h.mono fun _ ht e => ht (eq_neg_of_add_eq_zero_right e)
  filter_upwards [ae_all_iff.mpr nz] with t ht
  intro a ha
  rw [radius_pow ha.1]
  by_cases he : cover t ∈ exterior 1
  · exact (Real.rpow_le_rpow_of_nonpos hl (est ha.1.le ha.2 _ he).1 (by linarith)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => nn b t))
  unfold exterior at he
  simp only [mem_ofPred_eq,not_forall,not_not] at he
  obtain ⟨b,hb'⟩ := he
  have x := div_pos (norm_pos_iff.mpr (ht b)) shape_pos
  have k := Real.rpow_le_rpow_of_nonpos (pow_pos x 4)
    (radius_controls_tip b a hb'.1) (show -β/4 ≤ 0 by linarith)
  rw [← Real.rpow_natCast_mul x.le,show (4:ℕ)*(-β/4) = -β by push_cast; ring] at k
  exact (k.trans (Finset.single_le_sum (f:=fun b => f b t) (fun b _ => nn b t)
    (Finset.mem_univ b))).trans (le_add_of_nonneg_left lp)

theorem uniform_moment_bound {β : ℝ} (hp : 0 < β) (hb : β < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0:ℝ) 1, ∀ L : ℝ, 0 ≤ L →
    ∀ f : Resolved → Period, (∀ i, AEStronglyMeasurable (fun y => f y i) flatMeasure) →
    (∀ y, ‖f y‖ ≤ L * radiusAt a y ^ (-β)) →
      (∀ i, Integrable (fun y => f y i) flatMeasure) ∧ ‖moment f‖ ≤ L*C := by
  obtain ⟨g,hg,_,bound⟩ := common_weight_majorant hp hb
  let C := max (∫ t, g t) 1
  have cp : 0 < C := one_pos.trans_le (le_max_right _ _)
  refine ⟨C,cp,?_⟩
  intro a ha L hL f hf h
  have each (i : Fin 3) :
      Integrable (fun y => f y i) flatMeasure ∧ ‖moment f i‖ ≤ L*C := by
    have hm := hf i
    have le : ∀ᵐ t ∂volume, ‖f (cover t) i‖ ≤ L * g t := by
      filter_upwards [bound] with t ht
      exact ((norm_le_pi_norm (f (cover t)) i).trans (h _)).trans
        (mul_le_mul_of_nonneg_left (ht a ha) hL)
    unfold moment
    rw [← cover_preserves.map_eq] at hm ⊢
    rw [integrable_map_measure hm cover_preserves.measurable.aemeasurable,
      integral_map cover_preserves.measurable.aemeasurable hm]
    refine ⟨(hg.const_mul L).mono' (hm.comp_aemeasurable cover_preserves.measurable.aemeasurable) le,?_⟩
    refine (norm_integral_le_of_norm_le (hg.const_mul L) le).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hL
  exact ⟨fun i => (each i).1, (pi_norm_le_iff_of_nonneg (mul_nonneg hL cp.le)).mpr fun i => (each i).2⟩

end Ricci5.Kummer.Forms.IndependentMarking
