import Ricci5.KummerWeightedResponse
import Ricci5.KummerVolumeDefect

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Canonical volume and the scalar component in the augmentation of d*.
The determinant is affine in the trace for the disjoint rank-one defects. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000
open Matrix Metric
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

def volumeFactor (M : IndependentMarking) (y : Resolved) :=
  (M.wedgeDensity y).det ^ (1/3 : ℝ)

def massOfTriple (M : IndependentMarking) := ∫ y, M.volumeFactor y ∂flatMeasure

theorem volume_point (M : IndependentMarking) {p : Periods} {s : Tip → Bool}
    (h : M.Realizes p s) (y : Resolved) :
    0 < (M.wedgeDensity y).det ∧ (M.wedgeDensity y).det ≤ M.volumeFactor y ∧
    M.volumeFactor y ≤ 1 ∧ (M.wedgeDensity y).det = (M.wedgeDensity y).trace-2 := by
  unfold volumeFactor
  obtain ⟨b,e⟩ := M.density_model h y
  rw [e,raw_det _ (realizes_pos h b),raw_trace _ (realizes_pos h b)]
  have hd := (M.tip b).scale.relativeDensity_positive y
  have hu := RealGeometry.relativeDensity_le_one (M.tip b).scale y
  refine ⟨hd,?_,Real.rpow_le_one hd.le hu (by norm_num),by ring⟩
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd hu
    (by norm_num : (1/3:ℝ) ≤ 1)

theorem det_integral (M : IndependentMarking) {p : Periods} {s : Tip → Bool}
    (h : M.Realizes p s) :
    Integrable (fun y => (M.wedgeDensity y).det) flatMeasure ∧
    (∫ y, (M.wedgeDensity y).det ∂flatMeasure) =
      1 - (∑ b, magnitude (p b)^2)/2 := by
  have eq : (fun y => (M.wedgeDensity y).det) =
      fun y => (∑ i : Fin 3, M.wedgeDensity y i i) - 2 :=
    funext fun y => (M.volume_point h y).2.2.2
  have hi (i : Fin 3) (_ : i ∈ Finset.univ) := (M.wedge_integral h i i).1
  rw [eq]
  refine ⟨(integrable_finsetSum _ hi).sub (integrable_const _),?_⟩
  rw [integral_sub (integrable_finsetSum _ hi) (integrable_const _),integral_finsetSum _ hi]
  have av (i : Fin 3) := (M.wedge_integral h i i).2
  simp only [av,intersection,Matrix.one_apply_eq,integral_const,probReal_univ,one_smul,
    Fin.sum_univ_three,magnitude_sq,horizontal_sq,Finset.sum_add_distrib]
  simp only [sq]
  ring

theorem total_volume (M : IndependentMarking) {p : Periods} {s : Tip → Bool}
    (h : M.Realizes p s) :
    Integrable M.volumeFactor flatMeasure ∧
    1 - 24*‖p‖^2 ≤ M.massOfTriple ∧ M.massOfTriple ≤ 1 := by
  obtain ⟨hi,e⟩ := M.det_integral h
  have vi : Integrable M.volumeFactor flatMeasure := by
    apply Integrable.of_bound (C:=1)
    · exact (hi.aemeasurable.pow_const (1/3:ℝ)).aestronglyMeasurable
    filter_upwards with y
    obtain ⟨pos,lo,up,_⟩ := M.volume_point h y
    rwa [Real.norm_eq_abs,abs_of_pos (pos.trans_le lo)]
  have bd : (∑ b, magnitude (p b)^2) ≤ 48*‖p‖^2 := by
    have one (b : Tip) (i : Fin 3) : (p b i)^2 ≤ ‖p‖^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (p b) i).trans (norm_le_pi_norm p b)) 2
    calc
      _ ≤ ∑ _b : Tip, 3*‖p‖^2 := Finset.sum_le_sum fun b _ => by
        rw [magnitude_sq,horizontal_sq]
        linarith only [one b 0,one b 1,one b 2]
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,show Fintype.card Tip = 16 by decide,nsmul_eq_mul]
        push_cast
        ring
  refine ⟨vi,?_,?_⟩
  · refine le_trans ?_ (integral_mono hi vi (fun y => (M.volume_point h y).2.1))
    rw [e]; linarith
  · exact (integral_mono vi (integrable_const (1:ℝ)) fun y => (M.volume_point h y).2.2.1).trans_eq
      (by simp)

theorem volume_lower (M : IndependentMarking) {p : Periods} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) : 1/2 ≤ M.massOfTriple := by
  refine le_trans ?_ (M.total_volume h).2.1
  nlinarith [norm_nonneg p]

def scalarCoeff (M : IndependentMarking) (f : Resolved → ℝ) :=
  (∫ y, f y * M.volumeFactor y ∂flatMeasure) / M.massOfTriple

theorem scalar_unique (M : IndependentMarking) {p : Periods} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) {f : Resolved → ℝ}
    (hf : Integrable (fun y => f y * M.volumeFactor y) flatMeasure) (c : ℝ) :
    (∫ y, (f y - c) * M.volumeFactor y ∂flatMeasure) = 0 ↔ c = M.scalarCoeff f := by
  have mp : 0 < M.massOfTriple := (by norm_num : (0:ℝ)<1/2).trans_le (M.volume_lower h hp)
  simp_rw [sub_mul]
  rw [integral_sub hf ((M.total_volume h).1.const_mul c),integral_const_mul,sub_eq_zero,
    scalarCoeff,eq_div_iff mp.ne']
  exact eq_comm

open RealGeometry.GaugeWeight (radiusAt)
theorem weighted_scalar {β : ℝ} (hp : 0 < β) (hb : β < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0:ℝ) 1, ∀ (M : IndependentMarking) (p : Periods) (s : Tip → Bool),
    M.Realizes p s → ‖p‖ ≤ 1/8 → ∀ L : ℝ, 0 ≤ L →
    ∀ f : Resolved → ℝ, AEStronglyMeasurable f flatMeasure →
    (∀ y, |f y| ≤ L * radiusAt a y ^ (-β)) →
      Integrable (fun y => f y * M.volumeFactor y) flatMeasure ∧
      (∀ c, (∫ y, (f y - c) * M.volumeFactor y ∂flatMeasure) = 0 ↔ c = M.scalarCoeff f) ∧
      |M.scalarCoeff f| ≤ C*L := by
  obtain ⟨C,cp,get⟩ := uniform_moment_bound hp hb
  refine ⟨2*C,by positivity,?_⟩
  intro a ha M p s h hs L hl f hf hL
  let g : Resolved → Period := fun y _ => f y * M.volumeFactor y
  have hm (i : Fin 3) : AEStronglyMeasurable (fun y => g y i) flatMeasure :=
    hf.mul (M.total_volume h).1.aestronglyMeasurable
  have bnd (y : Resolved) : ‖g y‖ ≤ L * radiusAt a y ^ (-β) := by
    refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hL y))).mpr ?_
    intro i
    obtain ⟨hd,le,up,_⟩ := M.volume_point h y
    change ‖f y * M.volumeFactor y‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hd.trans_le le)]
    exact (mul_le_of_le_one_right (abs_nonneg _) up).trans (hL y)
  obtain ⟨hi,bd⟩ := get a ha L hl g hm bnd
  refine ⟨hi 0,M.scalar_unique h hs (hi 0),?_⟩
  have h0 : |∫ y, f y * M.volumeFactor y ∂flatMeasure| ≤ L*C :=
    (norm_le_pi_norm (moment g) 0).trans bd
  have low := M.volume_lower h hs
  rw [scalarCoeff,abs_div,abs_of_pos ((by norm_num : (0:ℝ)<1/2).trans_le low)]
  rw [div_le_iff₀ ((by norm_num : (0:ℝ)<1/2).trans_le low)]
  exact h0.trans ((show L*C = 2*C*L*(1/2) by ring).trans_le
    (mul_le_mul_of_nonneg_left low (by positivity)))

end Ricci5.Kummer.Forms.IndependentMarking
