import Ricci5.KummerPeriodFraming
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! All derivatives of the period marking have uniform bounds in relative
period coordinates. The norm on each input is the coordinate supremum norm,
while the magnitude used for rescaling is Euclidean. -/
noncomputable section
open Set Function
open scoped Quaternion
namespace Ricci5.Kummer.PeriodFrame

theorem horizontal_sq (p : Period) : (horizontal p)^2=p 0^2+p 1^2 := Real.sq_sqrt (by positivity)
theorem magnitude_sq (p : Period) : (magnitude p)^2=(horizontal p)^2+p 2^2 := Real.sq_sqrt (by positivity)

theorem horizontal_scale (p : Period) {r : ℝ} (hr : 0<r) : horizontal (r • p)=r*horizontal p := by
  have h : (horizontal (r • p))^2=(r*horizontal p)^2 := by
    rw [horizontal_sq,mul_pow,horizontal_sq]
    change (r*p 0)^2+(r*p 1)^2=_
    ring
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hr.le (Real.sqrt_nonneg _))).mp h

theorem magnitude_scale (p : Period) {r : ℝ} (hr : 0<r) : magnitude (r • p)=r*magnitude p := by
  have h : (magnitude (r • p))^2=(r*magnitude p)^2 := by
    rw [magnitude_sq,horizontal_scale p hr,mul_pow r (magnitude p) 2,magnitude_sq]
    change (r*horizontal p)^2+(r*p 2)^2=_
    ring
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hr.le (Real.sqrt_nonneg _))).mp h

theorem lift_scale (p : Period) {r : ℝ} (hr : 0<r) : lift (r • p)=lift p := by
  simp only [lift,horizontal_scale p hr,magnitude_scale p hr,Pi.smul_apply,smul_eq_mul,
    mul_div_mul_left _ _ hr.ne']

private def dilation (r : ℝ) (hr : 0<r) : Period ≃L[ℝ] Period where
  toFun v := r • v
  invFun v := r⁻¹ • v
  left_inv v := by simp [smul_smul,hr.ne']
  right_inv v := by simp [smul_smul,hr.ne']
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := by simp [smul_smul,mul_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

set_option maxHeartbeats 1000000 in
theorem lift_derivative_scale (n : ℕ) (p : Period) {r : ℝ} (hr : 0<r) :
    iteratedFDeriv ℝ n lift p=r^n • iteratedFDeriv ℝ n lift (r • p) := by
  let g := dilation r hr
  have he : lift ∘ g=lift := funext fun y => by change lift (r • y)=lift y; exact lift_scale y hr
  have h := g.iteratedFDerivWithin_comp_right lift (s:=(univ : Set Period))
    uniqueDiffOn_univ (x:=p) (mem_univ _) n
  simp only [preimage_univ,iteratedFDerivWithin_univ,he] at h
  rw [h]
  ext1 v
  change (iteratedFDeriv ℝ n lift (r • p)) (fun i => r • v i) = r^n • (iteratedFDeriv ℝ n lift (r • p)) v
  simpa using (iteratedFDeriv ℝ n lift (r • p)).map_smul_univ (fun _ : Fin n => r) v

private theorem component_bound (p : Period) (i : Fin 3) : |p i|≤magnitude p := by
  have hs : (p i)^2≤(magnitude p)^2 := by
    rw [magnitude_sq,horizontal_sq]
    fin_cases i
    · change (p 0)^2 ≤ _
      linarith only [sq_nonneg (p 1),sq_nonneg (p 2)]
    · change (p 1)^2 ≤ _
      linarith only [sq_nonneg (p 0),sq_nonneg (p 2)]
    · change (p 2)^2 ≤ _
      linarith only [sq_nonneg (p 0),sq_nonneg (p 1)]
  exact (sq_le_sq.mp hs).trans_eq (abs_of_nonneg (Real.sqrt_nonneg _))

/-- The constant depends only on derivative order and the fixed band. -/
theorem relative_lift_estimate (n : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ p : Period,
    0<magnitude p → |p 2|≤magnitude p/2 →
      (magnitude p)^n * ‖iteratedFDeriv ℝ n lift p‖ ≤ C := by
  let K : Set Period := Icc (fun _ => (-1:ℝ)) (fun _ => (1:ℝ)) ∩ {q | 1/2≤horizontal q}
  have hhor : Continuous horizontal := Real.continuous_sqrt.comp
    (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const hhor)
  have hcont : ContinuousOn (fun q => ‖iteratedFDeriv ℝ n lift q‖) K := by
    intro q hq
    have hh : 0<horizontal q := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hq.2
    have hlt : (n:WithTop ℕ∞)<(↑(⊤:ℕ∞) : WithTop ℕ∞) := WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n)
    exact ((lift_smoothAt hh).differentiableAt_iteratedFDeriv hlt).continuousAt.norm.continuousWithinAt
  obtain ⟨C,hC⟩ := hk.bddAbove_image hcont
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro p hr hb
  let q := (magnitude p)⁻¹ • p
  have hqm : magnitude q=1 := (magnitude_scale p (inv_pos.mpr hr)).trans (inv_mul_cancel₀ hr.ne')
  have hq₂ : |q 2| ≤ 1/2 := by
    change |(magnitude p)⁻¹*p 2|≤1/2
    rw [abs_mul,abs_of_pos (inv_pos.mpr hr)]
    calc
      _ ≤ (magnitude p)⁻¹*(magnitude p/2) := mul_le_mul_of_nonneg_left hb (inv_pos.mpr hr).le
      _ = _ := by field_simp
  have hK : q∈K := by
    refine ⟨⟨fun i => (abs_le.mp ((component_bound q i).trans_eq hqm)).1,
      fun i => (abs_le.mp ((component_bound q i).trans_eq hqm)).2⟩,?_⟩
    have hunit := magnitude_sq q
    rw [hqm] at hunit
    have hx : (q 2)^2≤(1/2:ℝ)^2 := (sq_le_sq.mpr (by simpa using hq₂))
    change 1/2 ≤ horizontal q
    nlinarith [show 0≤horizontal q from Real.sqrt_nonneg _]
  have hs := congrArg norm (lift_derivative_scale n q hr)
  have hscale : magnitude p • q=p := by simp [q,smul_smul,hr.ne']
  rw [hscale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr.le _)] at hs
  rw [←hs]
  exact (hC (mem_image_of_mem _ hK)).trans (le_max_left _ _)

end Ricci5.Kummer.PeriodFrame
