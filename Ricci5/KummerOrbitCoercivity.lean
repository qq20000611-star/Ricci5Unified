import Ricci5.KummerPrescribedFirstControl

variable [flatShapeData : Ricci5.Kummer.FlatShape]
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



theorem two_finite : FiniteDimensional ℝ Two := by
  apply FiniteDimensional.of_injective (rowA.prod rowB)
  intro a b eq
  apply sub_eq_zero.mp
  exact rows_zero (by rw [map_sub,show rowA a = rowA b from congrArg Prod.fst eq,sub_self])
    (by rw [map_sub,show rowB a = rowB b from congrArg Prod.snd eq,sub_self])

theorem pf_continuous : Continuous formPf := by
  let _ := two_finite
  have h₁ := rowA.continuous_of_finiteDimensional
  have h₂ := rowB.continuous_of_finiteDimensional
  simp_rw [show formPf = fun B => rowA B 0 * rowB B 0 - rowA B 1 * rowB B 1 +
    rowA B 2 * rowB B 2 from funext pf_rows]
  fun_prop

theorem cross_continuous : Continuous (fun x : Two × Two => formPfCross x.1 x.2) :=
  ((pf_continuous.comp (continuous_fst.add continuous_snd)).sub
    (pf_continuous.comp continuous_fst)).sub (pf_continuous.comp continuous_snd)

/-- The constant here is allowed to depend on the frame. -/
theorem split_coercivity (L : Period →ₗ[ℝ] Two) (pos : ∀ v, v ≠ 0 → 0 < formPf (L v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v B, (∀ x, formPfCross B (L x) = 0) →
      ‖L v + B‖^2 ≤ C * (formPf (L v) - formPf B) := by
  let _ := two_finite
  let S := Metric.sphere (0 : Period × Two) 1 ∩
    {z : Period × Two | ∀ x, formPfCross z.2 (L x) = 0}
  have cp : IsCompact S := by
    apply (isCompact_sphere _ _).inter_right
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq
      (cross_continuous.comp (continuous_snd.prodMk (continuous_const (y:=L x)))) continuous_const
  let f (z : Period × Two) := formPf (L z.1) - formPf z.2
  let g (z : Period × Two) := ‖L z.1 + z.2‖^2
  have fp (z) (hz : z ∈ S) : 0 < f z := by
    apply sub_pos.mpr
    by_cases hv : z.1 = 0
    · rw [hv,map_zero,show formPf 0 = 0 by simp [formPf,pf]]
      apply negative_complement L pos hz.2
      intro he
      have zz : z = 0 := Prod.ext hv he
      simpa [zz] using hz.1
    have nn : formPf z.2 ≤ 0 := by
      by_cases he : z.2 = 0
      · simp [he,formPf,pf]
      exact (negative_complement L pos hz.2 he).le
    exact nn.trans_lt (pos _ hv)
  have lc := L.continuous_of_finiteDimensional.comp (continuous_fst (Y:=Two))
  have ct : ContinuousOn (fun z => g z / f z) S :=
    (((lc.add continuous_snd).norm.pow 2).continuousOn).div
      ((pf_continuous.comp lc).sub (pf_continuous.comp continuous_snd)).continuousOn
      (fun z hz => (fp z hz).ne')
  obtain ⟨D,bd⟩ := cp.bddAbove_image ct
  refine ⟨max 1 D,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro v B ho
  let z : Period × Two := (v,B)
  by_cases e : z = 0
  · have a : v = 0 := congrArg Prod.fst e
    have b : B = 0 := congrArg Prod.snd e
    simp [a,b,formPf,pf]
  let t := ‖z‖⁻¹
  have hp := norm_pos_iff.mpr e
  have ht : 0 < t := inv_pos.mpr hp
  have hz : t • z ∈ S := by
    refine ⟨by simp [norm_smul,t,hp.ne'],?_⟩
    intro x
    change formPfCross (t • B) (L x) = 0
    rw [show formPfCross (t • B) (L x) = t * formPfCross B (L x) by
      simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply]; ring,ho,mul_zero]
  have a := (div_le_iff₀ (fp _ hz)).mp ((bd (mem_image_of_mem _ hz)).trans (le_max_right 1 D))
  have sm (X : Two) : formPf (t • X) = t^2 * formPf X := by
    simp only [formPf,pf,ContinuousAlternatingMap.smul_apply]; ring
  change ‖L (t • v) + t • B‖^2 ≤ max 1 D * (formPf (L (t • v)) - formPf (t • B)) at a
  rw [map_smul,←smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_pow,sm,sm,←mul_sub,
    mul_left_comm (max 1 D)] at a
  exact le_of_mul_le_mul_left a (by positivity)

end Ricci5.Kummer.Forms.IndependentMarking
