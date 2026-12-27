import Ricci5.PeriodicPhase
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Real.Pi.Bounds

/-! The terminal data are actual finite Fourier heat solutions on the circle.
Their pair has no common zero on an entire sufficiently late preterminal
strip. At either terminal event its size has uniform parabolic powers. -/

noncomputable section
open Set
namespace Ricci5.CircleHeat

def seedSize (n : ℕ) (s z : ℝ) : ℝ :=
  |jet 0 n 0 0 s z| + |jet 0 (n+1) 0 0 s z|

theorem seedSize_even (n : ℕ) (s z : ℝ) : seedSize n s (-z) = seedSize n s z := by
  simp only [seedSize, even]

theorem seedSize_periodic (n : ℕ) (s : ℝ) : Function.Periodic (seedSize n s) (2*Real.pi) := by
  intro z
  simp only [seedSize, periodic 0 n 0 s z, periodic 0 (n+1) 0 s z]

private theorem abs_difference (u v : ℝ) : abs (|u| - |v|) ≤ |u-v| := by
  simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le u v

private theorem size_error (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r s x : ℝ, 0 < r → r ≤ 1 → |s| ≤ r^2 → |x| ≤ r →
      |seedSize n s (Real.pi/2+x) -
        (|(heatPoly s n).eval x| + |(heatPoly s (n+1)).eval x|)| ≤ D*r^(n+2) := by
  obtain ⟨A,hA,ha⟩ := periodic_seed_taylor n
  obtain ⟨B,hB,hb⟩ := periodic_seed_taylor (n+1)
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro r s x hr hr1 hs hx
  have bound (i : ℕ) : abs (|jet 0 i 0 0 s (Real.pi/2+x)| - |(heatPoly s i).eval x|) ≤
        |jet 0 i 0 0 s (Real.pi/2+x) - (-1:ℝ)^i * (heatPoly s i).eval x| := by
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
      abs_difference (jet 0 i 0 0 s (Real.pi/2+x)) ((-1:ℝ)^i * (heatPoly s i).eval x)
  unfold seedSize
  rw [show ∀ u v w q : ℝ, u+v-(w+q)=(u-w)+(v-q) by intros; ring]
  apply (abs_add_le _ _).trans
  rw [add_mul]
  exact add_le_add ((bound n).trans (ha r s x hr hr1 hs hx))
    (((bound (n+1)).trans (hb r s x hr hr1 hs hx)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1 (by omega)) hB))

/-- Uniform local estimates at both mirror events for the periodic solution
itself. The terminal time in this signed variable is s = 0. -/
theorem periodic_seed_bounds (n : ℕ) :
    ∃ c C R : ℝ, 0 < c ∧ 0 < R ∧ R ≤ 1 ∧ ∀ s x r : ℝ,
      s ≤ 0 → 0 < r → r ≤ R → r^2 = x^2-s →
        ∀ a ∈ ({Real.pi/2, -(Real.pi/2)} : Set ℝ),
          c*r^(n+1) ≤ seedSize n s (a+x) ∧ seedSize n s (a+x) ≤ C*r^n := by
  obtain ⟨b,B,hb,model⟩ := heat_pair_radius_bounds n
  obtain ⟨D,hD,err⟩ := size_error n
  let R := min 1 (b/(2*(D+1)))
  have hpos : 0 < R := lt_min (by norm_num) (by positivity)
  have hR : R ≤ 1 := min_le_left _ _
  refine ⟨b/2,B+b/2,R,half_pos hb,hpos,hR,?_⟩
  have plus (s x r : ℝ) (hs : s ≤ 0) (hr : 0 < r) (hrR : r ≤ R) (h : r^2 = x^2-s) :
      b/2*r^(n+1) ≤ seedSize n s (Real.pi/2+x) ∧
      seedSize n s (Real.pi/2+x) ≤ (B+b/2)*r^n := by
    have hr1 := hrR.trans hR
    have hx : |x| ≤ r := by
      simpa only [abs_of_pos hr] using sq_le_sq.mp (show x^2 ≤ r^2 by linarith)
    have ht : |s| ≤ r^2 := by rw [abs_of_nonpos hs]; nlinarith [sq_nonneg x]
    have hDr : D*r ≤ b/2 := by
      have hle := (le_div_iff₀ (by positivity : 0 < 2*(D+1))).mp (hrR.trans (min_le_right _ _))
      nlinarith
    have small : D*r^(n+2) ≤ b/2*r^(n+1) := by
      calc _ = (D*r)*r^(n+1) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hDr (pow_nonneg hr.le _)
    have he := abs_le.mp ((err r s x hr hr1 ht hx).trans small)
    obtain ⟨lo,hi⟩ := model x s r hs hr hr1 h
    have hp := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr.le hr1 (show n ≤ n+1 by omega)) (half_pos hb).le
    constructor
    · linarith only [lo,he.1]
    · rw [add_mul]
      linarith only [hi,he.2,hp]
  intro s x r hs hr hrR h a ha
  rcases ha with ha | ha
  · subst a
    exact plus s x r hs hr hrR h
  · have ha' : a = -(Real.pi/2) := ha
    subst a
    rw [show -(Real.pi/2)+x = -(Real.pi/2+(-x)) by ring, seedSize_even]
    exact plus s (-x) r hs hr hrR (by simpa using h)

private theorem far_from_event (n : ℕ) {R : ℝ} (hr : 0 < R) (hr1 : R ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ ∀ s z : ℝ, |s| ≤ h → z ∈ Icc (0:ℝ) Real.pi →
      R/2 ≤ |z-Real.pi/2| → 0 < seedSize n s z := by
  let K := Icc (0:ℝ) Real.pi ∩ {z : ℝ | R/2 ≤ |z-Real.pi/2|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const
    ((continuous_id.sub continuous_const).abs))
  have hπ := Real.pi_gt_three
  have h0 : (0:ℝ) ∈ K := by
    refine ⟨⟨le_rfl, Real.pi_pos.le⟩, ?_⟩
    change R/2 ≤ |0-Real.pi/2|
    rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    linarith
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn ⟨0,h0⟩ (Real.continuous_cos.pow n).abs.continuousOn
  have hcos : Real.cos y ≠ 0 := by
    intro h
    have he : y = Real.pi/2 := Real.strictAntiOn_cos.injOn hy.1
      ⟨by positivity, by linarith⟩ (h.trans Real.cos_pi_div_two.symm)
    have hh : R/2 ≤ |y-Real.pi/2| := hy.2
    rw [he, sub_self, abs_zero] at hh
    linarith
  let b := |Real.cos y^n|
  have hb : 0 < b := abs_pos.mpr (pow_ne_zero _ hcos)
  let S := Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) Real.pi
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact S).bddAbove_image
    (jet_smooth 0 n 0 2).continuous.abs.continuousOn
  let A := max 1 D
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨min 1 (b/(2*A)), lt_min zero_lt_one (by positivity), ?_⟩
  intro s z hs hz hzR
  have hs1 : |s| ≤ 1 := hs.trans (min_le_left _ _)
  have diff := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (jet_time 0 n 0 0 u z).hasDerivWithinAt)
    (fun u hu => show ‖jet 0 n 0 2 u z‖ ≤ A by
      rw [Real.norm_eq_abs]
      exact (hD (mem_image_of_mem _ (show (u,z) ∈ S from ⟨hu,hz⟩))).trans (le_max_right _ _))
    (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by constructor <;> norm_num) (abs_le.mp hs1)
  simp only [Real.norm_eq_abs, sub_zero] at diff
  have hle := (le_div_iff₀ (by positivity : 0 < 2*A)).mp (hs.trans (min_le_right _ _))
  have hsmall : |jet 0 n 0 0 s z - jet 0 n 0 0 0 z| ≤ b/2 := diff.trans (by linarith)
  have hval : b ≤ |jet 0 n 0 0 0 z| := by
    simpa [terminal, b] using hmin (show z ∈ K from ⟨hz,hzR⟩)
  have htri := (abs_difference (jet 0 n 0 0 s z) (jet 0 n 0 0 0 z)).trans hsmall
  unfold seedSize
  linarith [abs_le.mp htri, abs_nonneg (jet 0 (n+1) 0 0 s z)]

/-- The two periodic heat components have no common zero anywhere on the
circle throughout one whole preterminal time interval. -/
theorem periodic_seed_nonzero (n : ℕ) :
    ∃ h : ℝ, 0 < h ∧ ∀ s ∈ Ioo (-h) 0, ∀ z : ℝ, 0 < seedSize n s z := by
  obtain ⟨c,_,R,hc,hR,hR1,hbound⟩ := periodic_seed_bounds n
  obtain ⟨H,hH,hfar⟩ := far_from_event n hR hR1
  let h := min H (R^2/4)
  have hh : 0 < h := lt_min hH (by positivity)
  refine ⟨h, hh, ?_⟩
  intro s hs
  have hsabs : |s| ≤ h := by rw [abs_of_neg hs.2]; linarith [hs.1]
  have onHalf (z : ℝ) (hz : z ∈ Icc (0:ℝ) Real.pi) : 0 < seedSize n s z := by
    by_cases hx : R/2 ≤ |z-Real.pi/2|
    · exact hfar s z (hsabs.trans (min_le_left _ _)) hz hx
    let x := z-Real.pi/2
    let r := Real.sqrt (x^2-s)
    have hp : 0 < x^2-s := by linarith [sq_nonneg x, hs.2]
    have hr : 0 < r := Real.sqrt_pos.mpr hp
    have he : r^2 = x^2-s := Real.sq_sqrt hp.le
    have hxr : x^2 ≤ (R/2)^2 := by
      apply sq_le_sq.mpr
      exact (not_le.mp hx).le.trans_eq (abs_of_pos (half_pos hR)).symm
    have ht := hsabs.trans (min_le_right H (R^2/4))
    rw [abs_of_neg hs.2] at ht
    have hrR : r ≤ R := by nlinarith
    have hg := (hbound s x r hs.2.le hr hrR he (Real.pi/2) (by simp)).1
    rw [show Real.pi/2+x = z by dsimp [x]; ring] at hg
    exact (mul_pos hc (pow_pos hr _)).trans_le hg
  intro z
  have hper : 0 < 2*Real.pi := by positivity
  let y := toIcoMod hper (-Real.pi) z
  let k := toIcoDiv hper (-Real.pi) z
  have hy : y ∈ Ico (-Real.pi) Real.pi := by
    simpa only [show -Real.pi+2*Real.pi = Real.pi by ring] using toIcoMod_mem_Ico hper (-Real.pi) z
  have hrep : y + k • (2*Real.pi) = z := toIcoMod_add_toIcoDiv_zsmul hper (-Real.pi) z
  rw [← hrep, (seedSize_periodic n s).zsmul k y]
  by_cases hys : 0 ≤ y
  · exact onHalf y ⟨hys,hy.2.le⟩
  · rw [← seedSize_even n s y]
    exact onHalf (-y) ⟨by linarith,by linarith [hy.1]⟩

end Ricci5.CircleHeat
