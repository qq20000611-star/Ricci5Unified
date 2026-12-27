import Ricci5.KummerSmallGradient

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Use the variable principal Hodge estimate on each gradient.
The zeroth Hodge row will be the elliptic equation and the remaining
three rows are curl combinations. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder
open LocalMetric
namespace SecondOrder
local notation "D" => partialDeriv
variable {O : Set E} {o c : E} {R t α A U F δ η ε K : ℝ}
  {u : I → E → ℝ} {a : Coefficients}

def FirstEstimate (α ε K : ℝ) : Prop :=
  ∀ (O : Set E) (o : E) (a : Coefficients) (u : I → E → ℝ) {R U J : ℝ},
      0<R → 0≤U → 0≤J → IsOpen O → closedBall o R⊆O →
      (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (u j) O) → CoefficientBounds a o R α ε →
      (∀ j p, p∈closedBall o R → |u j p|≤U) →
      (∀ k, HolderOn (chartVariableRows a u k) (closedBall o R) α J) →
      ∀ j i, ScaledBounds (chartGrad u j i) (closedBall o (R/2)) R α (K*(U+R^(1+α)*J))

def RowControl (a : Coefficients) (u : I → E → ℝ) (o : E) (R α F η : ℝ) : Prop :=
  ∀ A, InteriorBounds (chartGrad u) o R α A →
    ∀ c t, Fits o R c t → ∀ j k, HolderOn (chartVariableRows a (chartGrad u j) k)
      (closedBall c (2*t)) α ((F+η*A)/t/(2*t)^(1+α))

theorem inside_double (fit : Fits o R c t) : closedBall c (2*t) ⊆ closedBall o R :=
  (closedBall_subset_closedBall (by linarith [fit.1] : 2*t≤3*t)).trans fit.outer

structure Estimate (α ε K δ η : ℝ) : Prop where
  lo : 0<α
  hi : α<1
  pos : 0<K
  principal : FirstEstimate α ε K
  eta : 0<η
  step : 0<δ
  small : δ≤1
  absorb : 16*δ^α≤η
  balance : (1+4*K)*η=1/2

theorem parameters (ha : 0<α) (hb : α<1) :
    ∃ ε K δ η : ℝ, 0<ε ∧ Estimate α ε K δ η := by
  obtain ⟨ε,K,he,hK,H⟩ := variable_interior ha hb
  let η : ℝ := 1/2/(1+4*K)
  have pos : 0<η := by dsimp [η]; positivity
  obtain ⟨δ,hd,hs,h⟩ := small_step ha pos
  refine ⟨ε,K,δ,η,he,ha,hb,hK,H,pos,hd,hs,h,?_⟩
  dsimp [η]
  field_simp

theorem Estimate.hessian (e : Estimate α ε K δ η) (h : LocalField O o R U u)
    (coef : CoefficientBounds a o R α ε) (hF : 0≤F)
    (control : RowControl a u o R α F η) (H : InteriorBounds (chartGrad u) o R α A)
    (fit : Fits o R c t) (j i k : I) :
    ScaledBounds (D (chartGrad u j i) k) (closedBall c t) (2*t) α
      ((K*(2*U/δ+F+2*η*A))/t) := by
  have ht := fit.1
  have ht' : 0<2*t := by positivity
  have sub := inside_double fit
  have coeff := coefficientBounds_restrict ht'.le
    (show 2*t ≤ R by linarith [fit.2,dist_nonneg (x:=c) (y:=o)]) e.lo.le le_rfl sub coef
  have u0 := h.nonneg
  have hA := H.1
  have heta := e.eta
  have hδ := e.step
  have B := e.principal O c a (chartGrad u j) ht' (U:=(2*U/δ+η*A)/t)
    (J:=(F+η*A)/t/(2*t)^(1+α)) (by positivity) (by positivity)
    h.domain (sub.trans h.inside) (h.grad j) coeff
    (h.small_gradient e.lo e.hi fit H hδ e.small e.absorb j) (control A H c t fit j) i k
  rw [show 2*t/2=t by ring,mul_div_cancel₀ _ (Real.rpow_pos_of_pos ht' (1+α)).ne'] at B
  rw [show K*((2*U/δ+η*A)/t+(F+η*A)/t)=K*(2*U/δ+F+2*η*A)/t by ring] at B
  exact B

end SecondOrder
end Ricci5.Kummer.Schauder
