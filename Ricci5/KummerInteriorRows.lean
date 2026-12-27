import Ricci5.KummerLocalJetBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Localization of the variable principal rows. Both factors of each
coefficient times a first derivative are estimated on a cube where the
unknown derivative is measured at its own boundary scale. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder

def chartError (a : Coefficients) (u : I → E → ℝ) (k : I) (x : E) :=
  ∑ j, ∑ i, a k j i x*chartGrad u j i x

def chartVariableRows (a : Coefficients) (u : I → E → ℝ) (k : I) (x : E) :=
  coordinateRows u k x+chartError a u k x

def CoefficientBounds (a : Coefficients) (o : E) (R α ε : ℝ) : Prop :=
  ∀ k j i, (∀ p∈closedBall o R, |a k j i p|≤ε) ∧
    ∀ p∈closedBall o R, ∀ q∈closedBall o R, R^α*|a k j i p-a k j i q|≤ε*‖p-q‖^α

theorem four_sum_osc {f b : I → ℝ} {s B : ℝ} (hs : 0≤s) (h : ∀ i, s*|f i-b i|≤B) :
    s*|∑ i, f i-∑ i, b i|≤4*B := by
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ s*∑ i, |f i-b i| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hs
    _ = ∑ i, s*|f i-b i| := Finset.mul_sum _ _ _
    _ ≤ ∑ _ : I, B := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

theorem chart_error_osc {a : Coefficients} {u : I → E → ℝ} {o c : E} {R t α ε A : ℝ}
    (ha : 0<α) (ha' : α<1) (he : 0≤ε) (hcoef : CoefficientBounds a o R α ε)
    (h : InteriorBounds (chartGrad u) o R α A) (fit : Fits o R c t) (k : I)
    {p q : E} (hp : p∈closedBall c (3*t)) (hq : q∈closedBall c (3*t)) :
    t^(1+α)*|chartError a u k p-chartError a u k q|≤512*ε*A*‖p-q‖^α := by
  let d:=‖p-q‖^α
  have hA := h.1
  have hd : 0≤d := Real.rpow_nonneg (norm_nonneg _) _
  have ht := fit.1
  have htα := Real.rpow_nonneg ht.le α
  have ht1 := Real.rpow_nonneg ht.le (1+α)
  have htr := Real.rpow_le_rpow ht.le fit.radius ha.le
  have prod (j i : I) :
      t^(1+α)*|a k j i p*chartGrad u j i p-a k j i q*chartGrad u j i q|≤32*ε*A*d := by
    let b:=a k j i
    let g:=chartGrad u j i
    have hg := h.enlarge fit ha ha' j i
    have e := hcoef k j i
    have cb : t^α*|b p-b q|≤ε*d :=
      (mul_le_mul_of_nonneg_right htr (abs_nonneg _)).trans (e.2 p (fit.outer hp) q (fit.outer hq))
    have ag : |b p| *(t^(1+α)*|g p-g q|)≤ε*(16*A*d) :=
      mul_le_mul (e.1 p (fit.outer hp)) (hg.2 p hp q hq) (mul_nonneg ht1 (abs_nonneg _)) he
    have bg : (t^α*|b p-b q|)*(t*|g q|)≤(ε*d)*(16*A) :=
      mul_le_mul cb (hg.1 q hq) (mul_nonneg ht.le (abs_nonneg _)) (mul_nonneg he hd)
    change t^(1+α)*|b p*g p-b q*g q|≤_
    have eqn : b p*g p-b q*g q=b p*(g p-g q)+(b p-b q)*g q := by ring
    rw [eqn]
    calc
      _ ≤ t^(1+α)*(|b p*(g p-g q)|+|(b p-b q)*g q|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) ht1
      _ = |b p| *(t^(1+α)*|g p-g q|)+(t^α*|b p-b q|)*(t*|g q|) := by
        rw [abs_mul,abs_mul,Real.rpow_add ht,Real.rpow_one]; ring
      _ ≤ _ := (add_le_add ag bg).trans_eq (by ring)
  exact (four_sum_osc ht1 (fun j => four_sum_osc ht1 (prod j))).trans_eq (by dsimp [d]; ring)

theorem flat_row_on_window {a : Coefficients} {u : I → E → ℝ} {o c : E} {R t α ε A J : ℝ}
    (ha : 0<α) (ha' : α<1) (he : 0≤ε) (hcoef : CoefficientBounds a o R α ε)
    (h : InteriorBounds (chartGrad u) o R α A) (fit : Fits o R c t)
    (hr : ∀ k, HolderOn (chartVariableRows a u k) (closedBall o R) α J) (k : I) :
    HolderOn (coordinateRows u k) (closedBall c (3*t)) α (J+512*ε*A/t^(1+α)) := by
  intro p hp q hq
  have powpos := Real.rpow_pos_of_pos fit.1 (1+α)
  have H := chart_error_osc ha ha' he hcoef h fit k hp hq
  have err : |chartError a u k p-chartError a u k q|≤(512*ε*A/t^(1+α))*‖p-q‖^α := by
    calc
      _ ≤ (512*ε*A*‖p-q‖^α)/t^(1+α) := (le_div_iff₀ powpos).mpr (by simpa only [mul_comm _ (t^(1+α))] using H)
      _ = _ := by ring
  have e : coordinateRows u k p-coordinateRows u k q=
      (chartVariableRows a u k p-chartVariableRows a u k q)-(chartError a u k p-chartError a u k q) := by
    unfold chartVariableRows; ring
  rw [e,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hr k p (fit.outer hp) q (fit.outer hq)) err)

end Ricci5.Kummer.Schauder
