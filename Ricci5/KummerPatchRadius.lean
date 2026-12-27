import Ricci5.KummerSchauderCover
import Ricci5.KummerGaugeWeight

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The normalization scale of a valid Schauder patch is uniformly
comparable to the geometric radius at its centre. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open RealGeometry RealGeometry.GaugeWeight
namespace Physical.CutMetric.SchauderPatch

def scale (P : BackgroundScale) : SchauderPatch → ℝ
  | .cap .. => P.a
  | .cone _ _ r _ => r
  | .flat _ => 1

variable {A : SchauderPatch} {P : BackgroundScale} {y : Resolved} {δ : ℝ}

theorem valid.scale_pos (h : A.valid P y δ) : 0 < A.scale P := by
  cases A with
  | cap => exact P.ha
  | cone => exact h.1.1.1
  | flat => exact one_pos

private theorem factor_radius {a s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (h : fourth a y = s^4*t) : radiusAt a y = t^(1/4:ℝ) * s := by
  rw [radiusAt,h,Real.mul_rpow (pow_nonneg hs.le 4) ht,← Real.rpow_natCast_mul hs.le]
  norm_num
  exact mul_comm _ _

private theorem cone_radius (a : ℝ) {b : Tip} {i : Bool} {r : ℝ} {z : C2}
    (h : ConeSite y b i r z) : radiusAt a y = ((a/r)^4+1)^(1/4:ℝ)*r := by
  obtain ⟨hr,hz,hl,f,rfl,hf⟩ := h
  have nz : lead i z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hl)
  have ne : lead i (r • z) ≠ 0 := by
    rw [show lead i (r • z) = r • lead i z by cases i <;> rfl]
    exact smul_ne_zero hr.ne' nz
  apply factor_radius hr (by positivity)
  rw [fourth_shell hr b i f z ne hf.symm,hz,one_pow]

theorem uniform_scale (_hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : BackgroundScale, P.a ≤ 1 →
      ∀ (y : Resolved) (A : SchauderPatch), A.valid P y δ → radiusAt P.a y ≤ K * A.scale P := by
  obtain ⟨D,hD,H⟩ := radius_upper
  let w : R → ℝ := fun x => (1 + (radiusSq (coord.symm x))^2)^(1/4:ℝ)
  have hw : Continuous w :=
    (continuous_const.add ((radiusSq_continuous.comp coord.symm.continuous).pow 2)).rpow_const
      (fun _ => Or.inr (by norm_num))
  obtain ⟨m,hm⟩ := (isCompact_closedBall (0:R) δ⁻¹).exists_bound_of_continuousOn hw.continuousOn
  let K := max (max D m) ((2:ℝ)^(1/4:ℝ))
  have d : D ≤ K := (le_max_left D m).trans (le_max_left _ _)
  refine ⟨K,hD.trans_le d,?_⟩
  intro P hu y A h
  cases A with
  | flat x =>
    rw [scale,mul_one]
    exact (H P.ha hu y).trans d
  | cap b i z =>
    obtain ⟨f,rfl,hf,_⟩ := (show CapSite P y b i z from h.1)
    have wt := (le_abs_self _).trans (hm (coord z) (mem_closedBall_zero_iff.mpr h.2.1))
    have wz : (1+fibreSquare z)^(1/4:ℝ) ≤ m := by
      simpa only [w,ContinuousLinearEquiv.symm_apply_apply,radiusSq_square,Real.norm_eq_abs] using! wt
    rw [scale,factor_radius P.ha (add_nonneg zero_le_one (fibreSquare_nonneg z))
      (fourth_core b i f z hf.symm)]
    exact mul_le_mul_of_nonneg_right
      (wz.trans ((le_max_right D m).trans (le_max_left _ _))) P.ha.le
  | cone b i r z =>
    have site : ConeSite y b i r z := h.1.1
    have lt : P.a/r ≤ 1 := (div_le_one site.1).mpr h.1.2.1
    have le : (P.a/r)^4+1 ≤ 2 := by
      have h4 := pow_le_pow_left₀ (div_pos P.ha site.1).le lt 4
      norm_num at h4
      linarith
    rw [scale,cone_radius P.a site]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow (by positivity) le (by norm_num : (0:ℝ) ≤ 1/4)).trans
        (le_max_right _ _)) site.1.le

/-- A flat centre of a valid patch cannot approach a singular lift:
the whole ball of fixed radius around the centre must be regular. -/
private theorem flat_lower (hd : 0 < δ) :
    ∃ m : ℝ, 0 < m ∧ ∀ (P : BackgroundScale) (y : Resolved) (x : R),
      (flat x).valid P y δ → m ≤ radiusAt P.a y := by
  let q : R → FlatQuotient := fun z => quotientPoint (wrap z)
  let K := closedBall (0:R) δ⁻¹ ∩ ⋂ z : R, ⋂ (_ : q z ∉ regular), {x | δ ≤ dist z x}
  have compact : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.dist continuous_id))
  have reg {x : R} (hx : x ∈ K) : q x ∈ regular := by
    by_contra bad
    have h : δ ≤ dist x x := mem_iInter.mp (mem_iInter.mp hx.2 x) bad
    rw [dist_self] at h
    exact hd.not_ge h
  have mem {P : BackgroundScale} {y : Resolved} {x : R} (h : (flat x).valid P y δ) : x ∈ K := by
    refine ⟨mem_closedBall_zero_iff.mpr h.2.1,mem_iInter.mpr fun z => mem_iInter.mpr fun bad => ?_⟩
    exact le_of_not_gt (fun lt => bad (h.2.2 (mem_closedBall.mpr lt.le)).1)
  rcases K.eq_empty_or_nonempty with empty | ne
  · refine ⟨1,one_pos,?_⟩
    intro P y x h
    have no := mem h
    rw [empty] at no
    exact no.elim
  have qc : Continuous q := (show Continuous quotientPoint from continuous_quotient_mk').comp continuous_wrap
  obtain ⟨p,hp,hmin⟩ := compact.exists_isMinOn ne (base_continuous.comp qc).continuousOn
  have pos := base_pos_regular (reg hp)
  refine ⟨((base (q p))^2)^(1/4:ℝ),Real.rpow_pos_of_pos (sq_pos_of_pos pos) _,?_⟩
  intro P y x h
  have le : base (q p) ≤ base (q x) := hmin (mem h)
  have eq : q x = blowdown y := h.1.1
  rw [eq] at le
  exact Real.rpow_le_rpow (sq_nonneg _)
    ((pow_le_pow_left₀ pos.le le 2).trans (le_add_of_nonneg_left (by positivity : 0 ≤ P.a^4)))
    (by norm_num)

theorem uniform_radius (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : BackgroundScale) (y : Resolved) (A : SchauderPatch),
      A.valid P y δ → A.scale P ≤ K * radiusAt P.a y := by
  obtain ⟨m,hm,H⟩ := flat_lower hd
  let K := max 1 m⁻¹
  have one : 1 ≤ K := le_max_left _ _
  refine ⟨K,one_pos.trans_le one,?_⟩
  intro P y A h
  have le := le_mul_of_one_le_left (P.ha.le.trans (radius_lower P.ha y)) one
  cases A with
  | cap => exact (radius_lower P.ha y).trans le
  | cone b i r z =>
    have site : ConeSite y b i r z := h.1.1
    apply le_trans _ le
    rw [scale,cone_radius P.a site]
    exact le_mul_of_one_le_left site.1.le
      (Real.one_le_rpow (le_add_of_nonneg_left (by positivity)) (by norm_num))
  | flat x =>
    rw [scale]
    exact (inv_mul_cancel₀ hm.ne').symm.le.trans
      (mul_le_mul (le_max_right _ _) (H P y x h) hm.le (one_pos.le.trans one))

end Physical.CutMetric.SchauderPatch
end Ricci5.Kummer.Concentration
