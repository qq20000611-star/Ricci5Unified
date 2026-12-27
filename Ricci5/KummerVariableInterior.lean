import Ricci5.KummerInteriorRows

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Interior Schauder estimates for arbitrary smooth local one-forms. The
operator has small variable principal coefficients in the scaled C^α norm.
Only values and residual oscillations on the outer cube enter. No cutoff of
the unknown and no boundary condition are needed. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder

private theorem read_half_cube {g : I → I → E → ℝ} {o : E} {R α A : ℝ}
    (hR : 0<R) (ha : 0<α) (ha' : α<1) (h : InteriorBounds g o R α A) (j i : I) :
    ScaledBounds (g j i) (closedBall o (R/2)) R α (576*A) := by
  let t:=R/6
  have ht : 0<t := by dsimp [t]; positivity
  have he : 6*t=R := by dsimp [t]; ring
  have h3 : 3*t=R/2 := by dsimp [t]; ring
  have fit : Fits o R o t := ⟨ht,by rw [dist_self,zero_add,he]⟩
  have H := h.enlarge fit ha ha' j i
  rw [h3] at H
  have ha6 : (6:ℝ)^(1+α)≤36 := by
    calc
      _ ≤ (6:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by norm_num
  have poweq : R^(1+α)=(6:ℝ)^(1+α)*t^(1+α) := by rw [←Real.mul_rpow (by norm_num) ht.le,he]
  constructor
  · intro p hp
    calc
      _ = 6*(t*|g j i p|) := by rw [←mul_assoc,he]
      _ ≤ 6*(16*A) := by linarith [H.1 p hp]
      _ ≤ _ := by linarith [h.1]
  · intro p hp q hq
    rw [poweq,mul_assoc]
    exact (mul_le_mul ha6 (H.2 p hp q hq) (mul_nonneg (Real.rpow_nonneg ht.le _) (abs_nonneg _)) (by norm_num)).trans_eq (by ring)

/-- Uniform under changes of centre and radius, on any open chart containing
the closed outer cube. The scale factors refer to physical coordinates. -/
theorem variable_interior {α : ℝ} (ha : 0<α) (ha' : α<1) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ (O : Set E) (o : E) (a : Coefficients) (u : I → E → ℝ) {R U J : ℝ},
      0<R → 0≤U → 0≤J → IsOpen O → closedBall o R⊆O →
      (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (u j) O) → CoefficientBounds a o R α ε →
      (∀ j p, p∈closedBall o R → |u j p|≤U) →
      (∀ k, HolderOn (chartVariableRows a u k) (closedBall o R) α J) →
      ∀ j i, ScaledBounds (chartGrad u j i) (closedBall o (R/2)) R α (C*(U+R^(1+α)*J)) := by
  obtain ⟨K,hK,flat⟩ := local_chart_hodge ha ha'
  let ε:=1/(1024*K)
  have he : 0<ε := by dsimp [ε]; positivity
  refine ⟨ε,1152*K,he,by positivity,?_⟩
  intro O o a u R U J hR hU hJ hO hsub hreg hcoeff hu hr
  obtain ⟨A,hA,hmin⟩ := least_interior_bound (finite_interior_bound hR ha ha' hO hsub hreg)
  let D:=U+R^(1+α)*J
  have hD : 0≤D := add_nonneg hU (mul_nonneg (Real.rpow_nonneg hR.le _) hJ)
  have small : K*(512*ε*A)=A/2 := by dsimp [ε]; field_simp; ring
  have better : InteriorBounds (chartGrad u) o R α (K*(D+512*ε*A)) := by
    refine ⟨by have := hA.1; positivity,fun c t fit j i => ?_⟩
    have ht := fit.1
    have powpos := Real.rpow_pos_of_pos ht (1+α)
    let F:=J+512*ε*A/t^(1+α)
    have hF : 0≤F := by dsimp [F]; have := hA.1; positivity
    have bound := flat O u c ht hU hF hO
      (by rw [mul_comm t]; exact fit.outer.trans hsub) hreg
      (fun k p hp => hu k p (fit.outer (by simpa only [mul_comm t 3] using hp)))
      (fun k => by simpa only [mul_comm t 3,F] using flat_row_on_window ha ha' he.le hcoeff hA fit hr k) j i
    have e : t^(1+α)*F=t^(1+α)*J+512*ε*A := by dsimp [F]; field_simp
    have htR := Real.rpow_le_rpow ht.le fit.radius (show 0≤1+α by linarith)
    have hb : K*(U+t^(1+α)*F)≤K*(D+512*ε*A) := by
      rw [e]; apply mul_le_mul_of_nonneg_left _ hK.le
      dsimp [D]; linarith [mul_le_mul_of_nonneg_right htR hJ]
    exact ⟨fun p hp => (bound.1 p hp).trans hb,fun p hp q hq =>
      (bound.2 p hp q hq).trans (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have weak := hmin _ better
  have fixed : A≤2*K*D := by nlinarith
  intro j i
  have H := read_half_cube hR ha ha' hA j i
  have hb : 576*A≤(1152*K)*D := by linarith
  exact ⟨fun p hp => (H.1 p hp).trans hb,fun p hp q hq =>
    (H.2 p hp q hq).trans (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-- If the difference from the frozen principal rows vanishes at the centre,
a physical Lipschitz bound L gives a scaled coefficient bound of 2RL. -/
theorem lipschitz_coefficients {o : E} {a : Coefficients} {R L α : ℝ}
    (hR : 0<R) (hL : 0≤L) (ha : 0<α) (ha' : α<1) (hz : ∀ k j i, a k j i o=0)
    (hl : ∀ k j i, HolderOn (a k j i) (closedBall o R) 1 L) :
    CoefficientBounds a o R α (2*(L*R)) := by
  intro k j i
  let b:=a k j i
  have amp {p : E} (hp : p∈closedBall o R) : |b p|≤L*R := by
    have h := hl k j i p hp o (mem_closedBall_self hR.le)
    rw [hz,sub_zero,Real.rpow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (show ‖p-o‖≤R from hp) hL)
  have hLR := mul_nonneg hL hR.le
  refine ⟨fun _ hp => (amp hp).trans (by linarith),fun p hp q hq => ?_⟩
  let d:=‖p-q‖
  have hd : 0≤d := norm_nonneg _
  have hpow := Real.rpow_nonneg hR.le α
  have hdα := Real.rpow_nonneg hd α
  change R^α*|b p-b q|≤2*(L*R)*d^α
  by_cases h : d≤R
  · have rel := small_power (div_nonneg hd hR.le) ((div_le_one hR).mpr h) ha ha'.le
    rw [Real.div_rpow hd hR.le] at rel
    have e := (div_le_div_iff₀ hR (Real.rpow_pos_of_pos hR α)).mp rel
    have lip := hl k j i p hp q hq
    rw [Real.rpow_one] at lip
    calc
      _ ≤ R^α*(L*d) := mul_le_mul_of_nonneg_left lip hpow
      _ ≤ (L*R)*d^α := by nlinarith [mul_le_mul_of_nonneg_left e hL]
      _ ≤ _ := by nlinarith [mul_nonneg hLR hdα]
  · have hab : |b p-b q|≤2*(L*R) := (abs_sub _ _).trans ((add_le_add (amp hp) (amp hq)).trans_eq (by ring))
    exact (mul_le_mul (Real.rpow_le_rpow hR.le (le_of_not_ge h) ha.le) hab (abs_nonneg _) hdα).trans_eq (mul_comm _ _)

theorem coefficientBounds_restrict {a : Coefficients} {p o : E} {r R α ε δ : ℝ}
    (hr : 0≤r) (hrR : r≤R) (hα : 0≤α) (hε : ε≤δ)
    (hsub : closedBall p r⊆closedBall o R) (h : CoefficientBounds a o R α ε) :
    CoefficientBounds a p r α δ := by
  intro k j i
  obtain ⟨amp,osc⟩ := h k j i
  refine ⟨fun x hx => (amp x (hsub hx)).trans hε,fun x hx y hy => ?_⟩
  exact ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr hrR hα) (abs_nonneg _)).trans
    (osc x (hsub hx) y (hsub hy))).trans (mul_le_mul_of_nonneg_right hε (Real.rpow_nonneg (norm_nonneg _) _))

theorem frozen_interior {α : ℝ} (ha : 0<α) (ha' : α<1) :
    ∃ θ C : ℝ, 0<θ ∧ 0<C ∧ ∀ (O : Set E) (o : E) (a : Coefficients) (u : I → E → ℝ) {R L U J : ℝ},
      0<R → 0≤L → L*R≤θ → (∀ k j i, a k j i o=0) →
      (∀ k j i, HolderOn (a k j i) (closedBall o R) 1 L) →
      0≤U → 0≤J → IsOpen O → closedBall o R⊆O → (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (u j) O) →
      (∀ j p, p∈closedBall o R → |u j p|≤U) → (∀ k, HolderOn (chartVariableRows a u k) (closedBall o R) α J) →
      ∀ j i, ScaledBounds (chartGrad u j i) (closedBall o (R/2)) R α (C*(U+R^(1+α)*J)) := by
  obtain ⟨ε,C,he,hC,H⟩ := variable_interior ha ha'
  refine ⟨ε/2,C,half_pos he,hC,?_⟩
  intro O o a u R L U J hR hL hsmall hz hl hU hJ hO hi hreg hu hr
  have hc := lipschitz_coefficients hR hL ha ha' hz hl
  have hε : 2*(L*R)≤ε := by linarith
  exact H O o a u hR hU hJ hO hi hreg (fun k j i => ⟨
    fun x hx => ((hc k j i).1 x hx).trans hε,
    fun x hx y hy => ((hc k j i).2 x hx y hy).trans (mul_le_mul_of_nonneg_right hε (Real.rpow_nonneg (norm_nonneg _) _))⟩) hu hr

end Ricci5.Kummer.Schauder
