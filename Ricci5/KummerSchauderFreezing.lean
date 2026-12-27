import Ricci5.KummerSchauderPerturbation
import Ricci5.KummerSchauderRescaling

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Freezing a variable principal symbol on an actual small coordinate box.
The cutoff is applied to the coefficients. The input one-form has support
in the inner half-box, so that its actual equation is exactly preserved. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder

theorem eta_one_half {x : E} (h : ‖x‖≤1/2) : eta x=1 := by
  apply Radial.cutoff_inner
  have H (i : I) : (x i)^2≤(1/2:ℝ)^2 := by
    rw [←sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (x i)]) ((norm_le_pi_norm x i).trans h)
  unfold Hopf.mass
  linarith [H 0,H 1,H 2,H 3]

def localCoeff (g : E → ℝ) (o : E) (r : ℝ) (x : E) :=
  eta x*(g (zoomPoint o r x)-g o)

private theorem freezing_bounds {g : E → ℝ} {o : E} {r L H α : ℝ} (hr : 0<r)
    (hL : 0≤L) (hH : 0≤H) (hη : ∀ x y : E, |eta x-eta y|≤H*‖x-y‖) (ha : 0<α) (ha' : α<1)
    (hg : ∀ x∈closedBall o (r*2), ∀ y∈closedBall o (r*2), |g x-g y|≤L*‖x-y‖) :
    (∀ x, |localCoeff g o r x|≤(5+2*H)*(L*r)) ∧
    HolderOn (localCoeff g o r) univ α ((5+2*H)*(L*r)) := by
  let f (x : E) := g (zoomPoint o r x)-g o
  let B:=L*r
  have hB : 0≤B := mul_nonneg hL hr.le
  have hf {x : E} (hx : ‖x‖≤2) : |f x|≤2*B := by
    have ho := zoom_mem o hr.le (mem_closedBall_zero_iff.mpr hx)
    have h := hg _ ho _ (mem_closedBall_self (by positivity))
    have he : ‖zoomPoint o r x-o‖=r*‖x‖ := by simp [zoomPoint,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    rw [he] at h
    exact h.trans (by dsimp [B]; nlinarith [mul_le_mul_of_nonneg_left hx hB])
  have hdiff {x y : E} (hx : ‖x‖≤2) (hy : ‖y‖≤2) : |f x-f y|≤B*‖x-y‖ := by
    have h := hg _ (zoom_mem o hr.le (mem_closedBall_zero_iff.mpr hx)) _ (zoom_mem o hr.le (mem_closedBall_zero_iff.mpr hy))
    simpa only [f,sub_sub_sub_cancel_right,zoom_distance o hr.le,B,mul_assoc] using h
  have hη1 (x : E) : |eta x|≤1 := (abs_of_nonneg (Radial.cutoff_nonneg _)).trans_le (Radial.cutoff_le_one _)
  have outside {x : E} (h : ¬‖x‖≤2) : localCoeff g o r x=0 := by simp [localCoeff,eta.outside _ (lt_of_not_ge h)]
  have sup (x : E) : |localCoeff g o r x|≤2*B := by
    by_cases hx : ‖x‖≤2
    · change |eta x*f x|≤_
      simpa only [one_mul,abs_mul] using mul_le_mul (hη1 x) (hf hx) (abs_nonneg _) zero_le_one
    · rw [outside hx,abs_zero]; positivity
  have one_side {x y : E} (hx : ‖x‖≤2) (hy : ¬‖y‖≤2) :
      |localCoeff g o r x-localCoeff g o r y|≤(1+2*H)*B*‖x-y‖ := by
    rw [outside hy,sub_zero,localCoeff,abs_mul]
    have he := hη x y
    rw [eta.outside _ (lt_of_not_ge hy),sub_zero] at he
    exact (mul_le_mul he (hf hx) (abs_nonneg _) (mul_nonneg hH (norm_nonneg _))).trans
      (by nlinarith [mul_nonneg hB (norm_nonneg (x-y))])
  have lip (x y : E) : |localCoeff g o r x-localCoeff g o r y|≤(1+2*H)*B*‖x-y‖ := by
    by_cases hx : ‖x‖≤2 <;> by_cases hy : ‖y‖≤2
    · change |eta x*f x-eta y*f y|≤_
      rw [show eta x*f x-eta y*f y=eta x*(f x-f y)+(eta x-eta y)*f y by ring]
      calc
        _ ≤ |eta x*(f x-f y)|+|(eta x-eta y)*f y| := abs_add_le _ _
        _ ≤ 1*(B*‖x-y‖)+(H*‖x-y‖)*(2*B) := by
          rw [abs_mul,abs_mul]
          exact add_le_add (mul_le_mul (hη1 x) (hdiff hx hy) (abs_nonneg _) zero_le_one)
            (mul_le_mul (hη x y) (hf hy) (abs_nonneg _) (mul_nonneg hH (norm_nonneg _)))
        _ = _ := by ring
    · exact one_side hx hy
    · rw [abs_sub_comm,norm_sub_rev]; exact one_side hy hx
    · rw [outside hx,outside hy,sub_self,abs_zero]; positivity
  have hC : 0≤(5+2*H)*B := by positivity
  have hk : (1+2*H)*B≤(5+2*H)*B := by nlinarith
  have hm : 4*B≤(5+2*H)*B := by nlinarith [mul_nonneg hH hB]
  refine ⟨fun x => (sup x).trans (by linarith),fun x _ y _ => ?_⟩
  by_cases hs : ‖x-y‖≤1
  · exact (lip x y).trans (mul_le_mul hk (small_power (norm_nonneg _) hs ha ha'.le) (norm_nonneg _) hC)
  · have h₁ := Real.one_le_rpow (le_of_not_ge hs) ha.le
    have h₂ := (abs_sub _ _).trans (add_le_add (sup x) (sup y))
    nlinarith [mul_le_mul_of_nonneg_left h₁ hC]

/-- Each row is flat at the centre. The only variation condition is the
Lipschitz bound on the physical double box; the radius is quantified.
The conclusion applies to the original, untruncated principal rows. -/
theorem frozen_box_estimate {α : ℝ} (ha : 0<α) (ha' : α<1) :
    ∃ θ C : ℝ, 0<θ ∧ 0<C ∧ ∀ (a : Coefficients) (u : I → Field) (o : E) {r L U J : ℝ},
      0<r → 0≤L → L*r≤θ → (∀ k j i, a k j i o=0) →
      (∀ k j i x, x∈closedBall o (r*2) → ∀ y∈closedBall o (r*2), |a k j i x-a k j i y|≤L*‖x-y‖) →
      (∀ j x, 1/2<‖x‖ → u j x=0) → 0≤U → 0≤J → (∀ j x, |u j x|≤U) →
      (∀ k, HolderOn (variableRow (fun k j i x => a k j i (zoomPoint o r x)) u k) univ α J) →
      JetBound u α (C*(U+J)) := by
  obtain ⟨ε,C,he,hC,hest⟩ := small_perturbation_estimate ha ha'
  obtain ⟨H,hlip⟩ := eta.smooth.lipschitzWith_of_hasCompactSupport eta.compact (by simp)
  let G : ℝ := 5+2*(H:ℝ)
  have hG : 0<G := by dsimp [G]; positivity
  refine ⟨ε/G,C,div_pos he hG,hC,?_⟩
  intro a u o r L U J hr hL hsmall hzero hcoeff hsupport hU hJ hsup hrows
  let b : Coefficients := fun k j i => localCoeff (a k j i) o r
  have hsmall' : G*(L*r)≤ε := by rw [mul_comm]; exact (le_div_iff₀ hG).mp hsmall
  have hη (x y : E) : |eta x-eta y|≤(H:ℝ)*‖x-y‖ := by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hlip.dist_le_mul x y
  have hs : SmallCoefficients b α ε := by
    intro k j i
    obtain ⟨h1,h2⟩ := freezing_bounds hr hL H.coe_nonneg hη ha ha' (hcoeff k j i)
    exact ⟨fun x => (h1 x).trans hsmall',fun x hx y hy => (h2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right hsmall' (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have hc (j : I) : HasCompactSupport (u j) := HasCompactSupport.intro (isCompact_closedBall (0:E) (1/2))
    (fun x hx => hsupport j x (lt_of_not_ge (fun e => hx (mem_closedBall_zero_iff.mpr e))))
  have heq (k : I) : variableRow b u k=variableRow (fun k j i x => a k j i (zoomPoint o r x)) u k := by
    funext x
    unfold variableRow perturbation
    by_cases hx : ‖x‖≤1/2
    · simp [b,localCoeff,eta_one_half hx,hzero]
    · have hD (j i : I) : (u j).d i x=0 := by
        have e : (u j).val =ᶠ[𝓝 x] (fun _ => 0) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hx)] with z hz
          exact hsupport j z hz
        change LocalMetric.partialDeriv _ i x=0
        rw [LocalMetric.partial_germ_eq e,LocalMetric.partialDeriv_const]
      simp only [hD,mul_zero,Finset.sum_const_zero]
  exact hest b u hs hc hU hJ hsup (fun k => heq k ▸ hrows k)

end Ricci5.Kummer.Schauder
