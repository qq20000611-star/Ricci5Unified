import Ricci5.KummerCapCoercive

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Extend only the *model* frame estimate beyond the test boundary.
The supremum defining the radius is taken on the entire unit ball, so
doubling the displacement costs just a factor two in the entry error.
No physical cap or cutoff condition is asserted on the enlarged ball. -/
noncomputable section
open Set Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm Schauder

theorem wide_cap_entry {p : C2} {h : ℝ} (hd : h ≤ capTestRadius p)
    {x : E} (hx : x ∈ closedBall (0:E) (2*h)) (i j : Fin 2) :
    ‖capTestEntry p i j x - ![![(1:ℂ)/2,0],![0,2]] i j‖ ≤ 1/32 := by
  have sm (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (capTestEntry p i j) := by
    have coord : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => (p,y)) :=
      contDiff_const.prodMk contDiff_id
    simpa only [Function.comp_def] using (capTestEntry_smooth i j).comp coord
  let A := fun y : E => fun k l : Fin 2 => fderiv ℝ (capTestEntry p k l) y
  let B := sSup ((fun y : E => ‖A y‖) '' closedBall 0 1)
  have ca : Continuous A := continuous_pi fun k => continuous_pi fun l =>
    (sm k l).continuous_fderiv (by simp)
  have bound (y : E) (hy : y ∈ closedBall (0:E) 1) : ‖A y‖ ≤ B :=
    le_csSup ((isCompact_closedBall (0:E) 1).image ca.norm).bddAbove ⟨y,hy,rfl⟩
  have b0 := (norm_nonneg _).trans (bound 0 (mem_closedBall_self zero_le_one))
  change h ≤ (1/64)/(1+B) at hd
  have small := (le_div_iff₀ (by positivity : 0 < 1+B)).mp hd
  have size := mem_closedBall_zero_iff.mp hx
  have hh : 0 ≤ h := by linarith only [size,norm_nonneg x]
  have half : 2*h ≤ 1 := by linarith only [small,mul_nonneg hh b0]
  have slope (y : E) (hy : y ∈ closedBall (0:E) 1) :
      ‖fderiv ℝ (capTestEntry p i j) y‖ ≤ B :=
    ((norm_le_pi_norm (A y i) j).trans (norm_le_pi_norm (A y) i)).trans (bound y hy)
  have z : capTestEntry p i j 0 = ![![(1:ℂ)/2,0],![0,2]] i j := by
    simp only [capTestEntry,CenteredCap.location,map_zero,CenteredCap.point_at_zero,
      CenteredCap.normalized_center]
  have m := (convex_closedBall (0:E) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (sm i j).differentiable (by simp) y) slope
    (mem_closedBall_self zero_le_one) (closedBall_subset_closedBall half hx)
  rw [z,sub_zero,mul_comm] at m
  exact m.trans ((mul_le_mul_of_nonneg_right size b0).trans (by linarith only [small,hh]))

end Ricci5.Kummer.Concentration
end
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight Wirtinger ChartCompactness

private theorem wide_entry_error {a b : ℂ} (h : ‖a - b‖ ≤ 1/32) (u v : ℂ) :
    (b * u * star v).re - (a * u * star v).re ≤
      (1/32) * (Complex.normSq u + Complex.normSq v) := by
  rw [← Complex.sub_re,← sub_mul,← sub_mul]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_star,norm_sub_rev,mul_assoc,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  apply (mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg u) (norm_nonneg v))).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  nlinarith only [sq_nonneg (‖u‖ - ‖v‖),sq_nonneg ‖u‖,sq_nonneg ‖v‖]

theorem wide_cap_matrix_coercive {H : Fin 2 → Fin 2 → ℂ}
    (h : ∀ i j, ‖H i j - ![![(1:ℂ)/2,0],![0,2]] i j‖ ≤ 1/32) (w : C2) :
    realSquare w ≤ 4 * (∑ i, ∑ j, H i j * component w i * star (component w j)).re := by
  have diagonal (a : ℝ) (u : ℂ) :
      ((a : ℂ) * u * star u).re = a * Complex.normSq u := by
    rw [mul_assoc,Complex.star_def,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]
  have d₀ := diagonal (1/2) w.1
  have d₁ := diagonal 2 w.2
  push_cast at d₀ d₁
  have h₀₀ := wide_entry_error (h 0 0) w.1 w.1
  have h₀₁ := wide_entry_error (h 0 1) w.1 w.2
  have h₁₀ := wide_entry_error (h 1 0) w.2 w.1
  have h₁₁ := wide_entry_error (h 1 1) w.2 w.2
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,zero_mul,Complex.zero_re] at h₀₀ h₀₁ h₁₀ h₁₁
  simp only [realSquare,Fin.sum_univ_two,component,Matrix.cons_val_zero,Matrix.cons_val_one,
    Complex.add_re]
  linarith only [d₀,d₁,h₀₀,h₀₁,h₁₀,h₁₁,Complex.normSq_nonneg w.1,Complex.normSq_nonneg w.2]

end Ricci5.Kummer.RealGeometry
end

noncomputable section
open Set Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight Wirtinger HodgeAffine CenteredCap EHMaximum
open Schauder Concentration

private theorem wide_gram_covector (μ : Fin 2 → ℝ) (v : Fin 2 → C2) (w : C2) :
    (∑ i, ∑ j, HodgeAffine.gram μ v i j * component w i * star (component w j)) =
      ((∑ l, μ l * Complex.normSq (covPair w (v l)) : ℝ) : ℂ) := by
  simp only [HodgeAffine.gram,covPair,Fin.sum_univ_two,component,Matrix.cons_val_zero,
    Matrix.cons_val_one,Complex.ofReal_add,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self,
    starRingEnd_apply,star_add,star_mul']
  ring

private theorem wide_frame_energy (y w : C2) :
    HodgeOverlap.affineDualSquare 1 y w =
      2 * ∑ l, frameWeight 1 y l * Complex.normSq (covPair w (frame y l)) := by
  let u := HodgeOverlap.toCoframe y w
  have e₀ : covPair w (horizontal y) = u.1 := by
    rw [← HodgeOverlap.coframe_eval,covalue,vertical_horizontal]
    simp [horizontal,u]
  have e₁ : covPair w alongFibre = u.2 * (CapMetric.weight y.1 : ℂ) := by
    rw [← HodgeOverlap.coframe_eval y w alongFibre,covalue,vertical_fibre]
    simp [alongFibre,u]
  rw [Fin.sum_univ_two]
  change EHMaximum.dualSquare 1 y u = 2 * (_ * Complex.normSq (covPair w (horizontal y)) +
    _ * Complex.normSq (covPair w alongFibre))
  rw [e₀,e₁,Complex.normSq_mul,Complex.normSq_ofReal]
  simp [EHMaximum.dualSquare,frameWeight]
  field_simp [(CapMetric.weight_pos y.1).ne',(Q_pos one_pos y).ne']
  ring

private theorem wide_centered_energy (p y w : C2) :
    HodgeOverlap.affineDualSquare 1 y w = 2 * (∑ i, ∑ j, pulledInverse p y i j *
      component ((adapted p).dual w) i * star (component ((adapted p).dual w) j)).re := by
  rw [wide_frame_energy,pulledInverse,wide_gram_covector,Complex.ofReal_re]
  simp only [Frame.pair,relativeFrame,tangent_back]

theorem wide_cap_coercive :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : C2} {h : ℝ}, h ≤ capTestRadius p →
      ∀ x : E, x ∈ closedBall (0:E) (2*h) → ∀ w : C2,
        realSquare ((adapted p).dual w) ≤ C * HodgeOverlap.affineDualSquare 1 (location p x) w := by
  refine ⟨2,by norm_num,?_⟩
  intro p h hd x hx w
  have b := wide_cap_matrix_coercive (H:=pulledInverse p (location p x))
    (wide_cap_entry hd hx) ((adapted p).dual w)
  rw [wide_centered_energy p]
  exact b.trans_eq (by ring)

end Ricci5.Kummer.RealGeometry
