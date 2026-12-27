import Ricci5.KummerAxisVariance

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! An unconditional energy estimate for the first correction starting at zero.
A factor ε comes from the supremum of the determinant error and the second
factor comes from its exact integral. -/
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


theorem SolvesBalanceStep.first_row {M : IndependentMarking} {g : GaugeMetric}
    {A : Mat} {b : SmoothPotentialTriple} (eb : M.SolvesBalanceStep g A originTriple b)
    {p : Labels} (hn : A * intersection p * Aᵀ = 1) (i : Fin 3) (y : Resolved) :
    M.rowEnergy (b.val i) y ≤
      (1/4:ℝ) * ∑ j, (M.axisGram A y i j - (1:Mat) i j)^2 := by
  rw [rowEnergy,(eb i).2,balancedData]
  apply (normalizer_inverse_nonexpansive hn _).trans
  rw [dotProduct,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simp only [gramForcing,M.origin_quadratic,sub_zero,Matrix.smul_apply,Matrix.sub_apply,
    smul_eq_mul]
  exact le_of_eq (by ring)

theorem SolvesBalanceStep.first_energy {M : IndependentMarking} {g : GaugeMetric}
    {A : Mat} {b : SmoothPotentialTriple} (eb : M.SolvesBalanceStep g A originTriple b)
    {p : Labels} {s : Tip → Bool} (h : M.Realizes p s) (hn : A * intersection p * Aᵀ = 1)
    (det : M.densityClose) {ε : ℝ} (he : ∀ y, |(M.wedgeDensity y).det-1| ≤ ε) :
    M.energyGap b originTriple ≤ 18*ε*(∑ k, magnitude (p k)^2) := by
  let f (i j : Fin 3) (y : Resolved) := (M.axisGram A y i j - (1:Mat) i j)^2
  have it (i j) : Integrable (f i j) flatMeasure := (M.axisGram_variance h hn det he i j).1
  have bound (i : Fin 3) : (∫ y, M.exactEnergy (b.val i) y ∂flatMeasure) ≤
      6*ε*(∑ k, magnitude (p k)^2) := by
    have ir : Integrable (M.rowEnergy (b.val i)) flatMeasure :=
      (M.rowEnergy_cont (b.property i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have iz : Integrable (fun y => ∑ j, f i j y) flatMeasure :=
      integrable_finsetSum _ fun j _ => it i j
    apply (M.exactEnergy_le_rows h det (b.property i)).trans
    apply (mul_le_mul_of_nonneg_left (integral_mono ir (iz.const_mul (1/4:ℝ))
      (eb.first_row hn i)) (by norm_num : (0:ℝ) ≤ 4)).trans
    rw [integral_const_mul,integral_finsetSum _ (fun j _ => it i j),←mul_assoc]
    norm_num
    have le := Finset.sum_le_sum (s:=Finset.univ)
      (fun (j : Fin 3) _ => (M.axisGram_variance h hn det he i j).2)
    apply le.trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by push_cast; ring)
  rw [energyGap,show originTriple.val = 0 from rfl,sub_zero]
  unfold tripleEnergy
  rw [integral_finsetSum _ (fun i _ => (M.exactEnergy_integral h (b.property i)).1)]
  apply (Finset.sum_le_sum fun i _ => bound i).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by push_cast; ring)

theorem relative_period_mass {C R : ℝ} (hr : 0 < R) {p u : Labels}
    (hm : ∀ b, magnitude (p b+u b) ≤ C) :
    (∑ b, magnitude (relativePeriod (R^8) p u b)^2) ≤
      (Fintype.card Tip:ℝ) * C ^ 2 * R^32 := by
  have term (b : Tip) : magnitude (relativePeriod (R^8) p u b)^2 ≤ C ^ 2*R^32 := by
    rw [relativePeriod,magnitude_scale _ (by positivity),mul_pow]
    have lo : 0 ≤ magnitude (p b+u b) := Real.sqrt_nonneg _
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lo (hm b) 2) (by positivity :
      (0:ℝ) ≤ ((R^8)^2)^2)).trans
    exact le_of_eq (by ring)
  apply (Finset.sum_le_sum fun b _ => term b).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

theorem uniform_first_energy (C : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ R ∈ Ioc (0:ℝ) 1, ∀ (p u : Labels) (s : Tip → Bool)
      (M : IndependentMarking), M.Realizes (relativePeriod (R^8) p u) s →
      (∀ b, magnitude (p b+u b) ≤ C) → M.densityClose →
      ∀ (A : Mat), A * intersection (relativePeriod (R^8) p u) * Aᵀ = 1 →
      ∀ (g : GaugeMetric) (b : SmoothPotentialTriple), M.SolvesBalanceStep g A originTriple b →
        M.energyGap b originTriple ≤ L * R^60 := by
  obtain ⟨H,hp,get⟩ := determinant_error C
  refine ⟨18*H*Fintype.card Tip*C ^ 2,by positivity,?_⟩
  intro R hr p u s M h hm det A hn g b eb
  apply (eb.first_energy h hn det (fun y => (get R hr p u s M h hm y).2.1)).trans
  apply (mul_le_mul_of_nonneg_left (relative_period_mass hr.1 hm)
    (show 0 ≤ 18*(H*R^28) by positivity)).trans
  exact le_of_eq (by ring)


end Ricci5.Kummer.Forms.IndependentMarking
