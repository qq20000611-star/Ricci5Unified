import Ricci5.KummerCapacityVolume
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The exact radial distribution on the unit four-torus and the L² integrability
of the singular weights used in the flat limit of the elliptic gluing argument. -/
noncomputable section
open MeasureTheory Set Metric Function
open scoped ENNReal
namespace Ricci5.Kummer.FlatHodge

def radialRank (p x : Torus) : ℝ := (2*dist x p)^4

theorem dist_le_half (x p : Torus) : dist x p≤1/2 := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1/2)).mpr
  intro i
  simpa using (AddCircle.norm_le_half_period 1 (x:=(x-p) i) one_ne_zero)

/-- For normalized Haar measure, (2 dist(x,p))^4 is uniform on the unit interval. -/
theorem radialRank_preserving (p : Torus) :
    MeasurePreserving (radialRank p) flatVolume (volume.restrict (Ioc (0:ℝ) 1)) := by
  have hm : Measurable (radialRank p) := by unfold radialRank; fun_prop
  refine ⟨hm,Measure.ext_of_Iic _ _ (fun t => ?_)⟩
  rw [Measure.map_apply hm measurableSet_Iic,Measure.restrict_apply measurableSet_Iic]
  have hi : Iic t ∩ Ioc (0:ℝ) 1=Ioc 0 (min t 1) := by ext z; simp [and_left_comm]
  rw [hi,Real.volume_Ioc,sub_zero]
  by_cases ht : t<0
  · have he : radialRank p ⁻¹' Iic t=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (not_lt_of_ge (show 0≤radialRank p x from by unfold radialRank; positivity)) (lt_of_le_of_lt hx ht)
    rw [he,measure_empty,ENNReal.ofReal_of_nonpos ((min_le_left _ _).trans ht.le)]
  by_cases h1 : 1≤t
  · have he : radialRank p ⁻¹' Iic t=univ := by
      apply eq_univ_of_forall
      intro x
      have hx := dist_le_half x p
      exact (pow_le_one₀ (by positivity : 0≤2*dist x p) (by linarith : 2*dist x p≤1)).trans h1
    rw [he,measure_univ,min_eq_right h1,ENNReal.ofReal_one]
  have ht₀ := le_of_not_gt ht
  let r := Real.sqrt (Real.sqrt t)/2
  have hr : 0≤r := by dsimp [r]; positivity
  have hpower : (2*r)^4=t := by
    rw [show 2*r=Real.sqrt (Real.sqrt t) by dsimp [r]; ring,pow_succ (n:=3)]
    nlinarith [Real.sq_sqrt (Real.sqrt_nonneg t),Real.sq_sqrt ht₀,
      congrArg (fun z : ℝ => z^2) (Real.sq_sqrt (Real.sqrt_nonneg t))]
  have hsmall : 2*r≤1 := (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : 4≠0)).mp
    (by rw [hpower,one_pow]; exact le_of_not_ge h1)
  have he : radialRank p ⁻¹' Iic t=closedBall p r := by
    ext x
    change (2*dist x p)^4≤t ↔ dist x p≤r
    rw [←hpower,pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4≠0)]
    exact mul_le_mul_iff_right₀ zero_lt_two
  rw [he,min_eq_left (le_of_not_ge h1),←hpower,←flatVolume_closedBall p hr hsmall,
    measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem radial_power (p : Torus) (q : ℝ) (x : Torus) :
    (dist x p)^q = (2:ℝ)^(-q)*(radialRank p x)^(q/4) := by
  rw [radialRank,←Real.rpow_natCast_mul (by positivity),show (4:ℕ)*(q/4)=q from by ring,
    Real.mul_rpow (by norm_num) dist_nonneg,Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  rw [inv_mul_cancel_left₀ (Real.rpow_pos_of_pos zero_lt_two q).ne']

/-- Haar integral at an arbitrary centre, for every locally integrable exponent. -/
theorem radial_moment (p : Torus) {q : ℝ} (hq : -4<q) :
    Integrable (fun x => (dist x p)^q) flatVolume ∧
    (∫ x, (dist x p)^q ∂flatVolume)=(2:ℝ)^(-q)/(1+q/4) := by
  have he : (fun x => (dist x p)^q) = fun x => (2:ℝ)^(-q)*(radialRank p x)^(q/4) := funext (radial_power p q)
  have hq' : -1<q/4 := by linarith
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hi : Integrable (fun y : ℝ => y^(q/4)) μ := (intervalIntegral.intervalIntegrable_rpow' hq').1
  have hp := radialRank_preserving p
  have hmeas : AEStronglyMeasurable (fun y : ℝ => y^(q/4)) (Measure.map (radialRank p) flatVolume) := by
    rw [hp.map_eq]; exact hi.aestronglyMeasurable
  rw [he]
  refine ⟨(hp.integrable_comp_of_integrable hi).const_mul _,?_⟩
  rw [integral_const_mul,←integral_map hp.measurable.aemeasurable hmeas,hp.map_eq,
    ←intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl hq')]
  rw [Real.one_rpow,Real.zero_rpow (by linarith : q/4+1≠0),sub_zero,add_comm (q/4) 1]
  ring

theorem radial_weight_memLp (p : Torus) {δ : ℝ} (hδ : -2<δ) :
    MemLp (fun x => (dist x p)^δ) 2 flatVolume := by
  have hm : Measurable (fun x : Torus => (dist x p)^δ) := (continuous_id.dist continuous_const).measurable.pow_const _
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have he (x : Torus) : ((dist x p)^δ)^2=(dist x p)^(2*δ) := by
    rw [←Real.rpow_mul_natCast dist_nonneg]; norm_num; ring_nf
  simp_rw [he]
  exact (radial_moment p (by linarith : -4<2*δ)).1

end Ricci5.Kummer.FlatHodge
