import Ricci5.KummerOrbitAxisDecay

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instComparisonDecayTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : IndependentMarking} {p : Labels} {σ : Tip → Bool} {b : Tip}
  {d D a : ℝ}

def modeCost (d D : ℝ) := 4 * (D^2 * (1 + (d^4)⁻¹))^2 * (1 + 5 * profileCost)

theorem modeCost_nonneg (d D : ℝ) : 0 ≤ modeCost d D := by
  have h := profileCost_nonneg
  unfold modeCost
  positivity

theorem comparison_density_decay (r : M.Realizes p σ) (hs : (M.tip b).scale.S < modeShell)
    (hd : 0 < d) (ha : 0 < a) (strip : (M.tip b).scale.a ∈ Icc (d*a) (D*a))
    {y : Resolved} (F : SurfaceFrame y) :
    let U := M.comparisonTest b F.index F.parameter.val;
    -framePair F U U ≤ modeCost d D * (a^2 / (radiusAt a y)^4)^2 := by
  intro U
  have nn := modeCost_nonneg d D
  by_cases z : U = 0
  · rw [z,framePair,cross_zero_right,zero_div,neg_zero]
    positivity
  rcases F with ⟨i,x,rfl⟩
  cases i with
  | window => exact (z rfl).elim
  | cap c s =>
    have e : c = b := by
      by_contra ne
      apply z
      change M.comparisonTest b (.cap c s) x.val = 0
      simp [comparisonTest,fixedTest,ne]
    subst c
    let P := (M.tip b).scale
    let q := capQ P.a modeShell x.val
    let ρ := radiusAt a (chartParam b s x)
    have qp : 0 < q := capQ_pos P.ha modeShell_pos _
    have rp : 0 < ρ := ha.trans_le (radius_lower ha _)
    obtain ⟨_,l,k⟩ := mode_q_bounds P (r b).2.2.1 hs x
    have aq : a^4 ≤ (d^4)⁻¹ * q^2 := by
      rw [←div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm,←mul_pow]
      exact (pow_le_pow_left₀ (by positivity) strip.1 4).trans l
    have rq : ρ^4 ≤ (1 + (d^4)⁻¹) * q^2 := by
      rw [show ρ^4 = _ from chart_radius_four ha b s x,add_mul,one_mul,add_comm]
      exact add_le_add k aq
    have rat : P.a^2 / q^2 ≤ D^2 * (1 + (d^4)⁻¹) * (a^2 / ρ^4) := by
      rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul (pow_le_pow_left₀ P.ha.le strip.2 2) rq (by positivity)
        (sq_nonneg _)).trans_eq (by ring)
    have co : Complex.normSq (ChartIndex.cap b s).areaCoefficient = 1/4 := by
      cases s <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
    change -(formPfCross (M.comparisonTest b (.cap b s) x.val) (M.comparisonTest b (.cap b s) x.val) /
      (2*Complex.normSq (ChartIndex.cap b s).areaCoefficient)) ≤ modeCost d D * (a^2 / ρ^4)^2
    rw [cross_diagonal,comparison_pf hs,co]
    have c := profileCost_nonneg
    have bd := (neg_le_abs _).trans ((mode_pf_bound P (r b).2.2.1 hs x).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) rat 2) (by positivity)))
    unfold modeCost
    change -(2*modePf P.a modeShell x.val / (2*(1/4))) ≤ _
    calc
      _ = 4 * (-modePf P.a modeShell x.val) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left bd (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)


theorem comparison_energy_decay (hd : 0 < d) (D : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {M : IndependentMarking} {p : Labels} {σ : Tip → Bool},
      M.Realizes p σ → M.densityClose → ∀ {a : ℝ}, 0 < a → a ≤ 1 → ∀ b,
      (M.tip b).scale.S < modeShell → (M.tip b).scale.a ∈ Icc (d*a) (D*a) →
      ∀ y, M.comparisonEnergy b y ≤ L * (a^2 / (radiusAt a y)^4)^2 := by
  obtain ⟨U,up,ub⟩ := RealGeometry.GaugeWeight.radius_upper
  let T := D^2 * (collarCost / (2*Real.pi)) * U^4
  have cp := collarCost_pos
  refine ⟨12*T^2 + modeCost d D,add_nonneg (by positivity) (modeCost_nonneg _ _),?_⟩
  intro M p σ r det a ha al b hs strip y
  let ρ := radiusAt a y
  let F := M.collarAtlas.atlas.frame y
  let X := M.collarAtlas.atFrame (M.comparisonTest b) y
  have rp : 0 < ρ := ha.trans_le (radius_lower ha y)
  have sz : M.comparisonSize b ≤ T * (a^2 / ρ^4) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    unfold comparisonSize T
    exact (mul_le_mul (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (M.tip b).scale.ha.le strip.2 2) (by positivity : 0 ≤ collarCost/(2*Real.pi)))
      (pow_le_pow_left₀ rp.le (ub ha al y) 4) (by positivity) (by positivity)).trans_eq (by ring)
  have v : rowSquare (M.pairRows F.index F.parameter.val X) ≤ 3 * (T * (a^2 / ρ^4))^2 := by
    rw [M.comparison_rows b y]
    exact rowSquare_le fun j => (comparisonRow_bound hs (r b).2.2.1 j y).trans sz
  have c : M.frameCoeff F X ⬝ᵥ M.pairRows F.index F.parameter.val X ≤
      2 * rowSquare (M.pairRows F.index F.parameter.val X) := frameCoeff_bound r det X
  have h : -framePair F X X ≤ modeCost d D * (a^2 / ρ^4)^2 :=
    comparison_density_decay r hs hd ha strip F
  change 2 * (M.frameCoeff F X ⬝ᵥ M.pairRows F.index F.parameter.val X) -
    framePair F X X ≤ (12*T^2 + modeCost d D) * (a^2 / ρ^4)^2
  rw [sub_eq_add_neg,add_mul]
  exact add_le_add (by
    have k := c.trans (mul_le_mul_of_nonneg_left v (by norm_num))
    exact (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)) h

end Ricci5.Kummer.Forms.IndependentMarking
