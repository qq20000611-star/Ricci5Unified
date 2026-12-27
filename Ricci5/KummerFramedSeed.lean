import Ricci5.KummerRadialFraming
import Ricci5.KummerFramingEstimates
import Ricci5.PhasePerturbation

/-! The small three-component phase ball supplies marked Kummer links at both
prospective events. The flat quaternionic two-forms fix the pullback convention. -/
noncomputable section
open Set
open scoped Quaternion InnerProductSpace
namespace Ricci5.Kummer.PeriodFrame
open CircleHeat

def components (v : PeriodVector) : Period := fun i => v i

theorem magnitude_components (v : PeriodVector) : magnitude (components v) = ‖v‖ := by
  rw [magnitude,horizontal_sq,EuclideanSpace.norm_eq]
  simp [components,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,add_assoc]

theorem perturbed_band {u e : PeriodVector} (hu : 0<‖u‖) (hplane : u 2=0)
    (he : ‖e‖≤‖u‖/3) : let p := components (u+e)
    0<horizontal p ∧ |p 2|≤magnitude p/2 := by
  dsimp only
  have hlo : ‖u‖ ≤ ‖u+e‖+‖e‖ := by simpa using norm_sub_le (u+e) e
  have hn : 0<‖u+e‖ := by linarith
  have hcoord : |components (u+e) 2| ≤ ‖e‖ := by
    change |u 2+e 2|≤_
    rw [hplane,zero_add,←Real.norm_eq_abs]
    exact PiLp.norm_apply_le e 2
  have hm := magnitude_components (u+e)
  have hband : |components (u+e) 2|≤magnitude (components (u+e))/2 := by linarith
  refine ⟨?_,hband⟩
  have hs := magnitude_sq (components (u+e))
  have hs₂ : (components (u+e) 2)^2 ≤ (magnitude (components (u+e))/2)^2 :=
    sq_le_sq.mpr (hband.trans_eq (abs_of_nonneg (show 0≤magnitude (components (u+e))/2 by rw [hm]; positivity)).symm)
  have hh : 0≤horizontal (components (u+e)) := Real.sqrt_nonneg _
  nlinarith

/-- One fixed weighted tolerance suffices for the entire preterminal band
near both events, including noises with a nonzero third component. -/
theorem corrected_period_band (m : ℕ) : ∃ δ R : ℝ, 0<δ ∧ 0<R ∧ ∀ lam s x r : ℝ,
    0<lam → s≤0 → 0<r → r≤R → r^2=x^2-s →
    ∀ a∈({Real.pi/2,-(Real.pi/2)} : Set ℝ), ∀ e : PeriodVector,
    ‖e‖≤δ*lam^2*r^(2*m+1) →
    let p := components (seedVector m lam s (a+x)+e)
    0<horizontal p ∧ |p 2|≤magnitude p/2 := by
  obtain ⟨c,_,R,hc,hR,_,bound⟩ := periodic_seed_bounds (2*m)
  refine ⟨c/6,R,by positivity,hR,?_⟩
  intro lam s x r hlam hs hr hrR he a ha e herr
  have lo := (bound s x r hs hr hrR he a ha).1
  have hn := (seedNorm_comparison (2*m) s (a+x)).1
  have hp : 0 < seedNorm (2*m) s (a+x) := by linarith [mul_pos hc (pow_pos hr (2*m+1))]
  apply perturbed_band
  · rw [seedVector_norm]; positivity
  · simp [seedVector]
  · rw [seedVector_norm]
    exact herr.trans (calc
      c/6*lam^2*r^(2*m+1) = lam^2*(c*r^(2*m+1)/2)/3 := by ring
      _ ≤ _ := by gcongr; linarith only [lo,hn])

/-- Flat Kähler two-form with imaginary quaternion e as its complex structure. -/
def flatForm (e v w : ℍ) := ⟪e*v,w⟫_ℝ

private theorem unit_inner {q : ℍ} (hq : Quaternion.normSq q=1) (v w : ℍ) :
    ⟪q*v,q*w⟫_ℝ = ⟪v,w⟫_ℝ := by
  rw [Quaternion.normSq_eq_norm_mul_self] at hq
  have hn : ‖q‖=1 := by nlinarith [norm_nonneg q]
  have h := norm_add_sq_real (q*v) (q*w)
  rw [←mul_add,norm_mul,norm_mul,norm_mul,hn,one_mul,one_mul,one_mul] at h
  linarith only [h,norm_add_sq_real v w]

theorem flatForm_pullback {q : ℍ} (hq : Quaternion.normSq q=1) (e v w : ℍ) :
    flatForm e (q*v) (q*w)=flatForm (star q*e*q) v w := by
  have he : e*(q*v)=q*((star q*e*q)*v) := by
    rw [←mul_assoc q,←mul_assoc q,←mul_assoc q,Quaternion.self_mul_star,hq]
    simp [mul_assoc]
  rw [flatForm,he,unit_inner hq,flatForm]

/-- Pulling back the rotated flat form by left multiplication by the
chosen lift gives the original reference form, on actual quaternion vectors. -/
theorem lift_flatForm {p : Period} (hh : 0<horizontal p) (v w : ℍ) :
    flatForm (imaginary (p 0/magnitude p) (p 1/magnitude p) (p 2/magnitude p)) (lift p*v) (lift p*w) =
      flatForm (imaginary 1 0 0) v w := by
  rw [←lift_carries hh,flatForm_pullback (lift_unit hh)]
  congr 1
  simp only [mul_assoc]
  rw [Quaternion.star_mul_self,lift_unit hh]
  simp [←mul_assoc,Quaternion.star_mul_self,lift_unit hh]

end Ricci5.Kummer.PeriodFrame
