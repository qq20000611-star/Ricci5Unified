import Ricci5.KummerCriticalShell

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The critical positive energy of the actual first correction has no logarithmic loss. -/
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

open RealGeometry.GaugeWeight (radiusAt radius_lower)


theorem critical_mass :
    ∃ J : ℝ, 0 < J ∧ ∀ a ∈ Ioc (0:ℝ) 1, (∫ y, criticalWeight a y ∂flatMeasure) ≤ J := by
  obtain ⟨J,jp,get⟩ := uniform_moment_bound (β:=3/2) (by norm_num) (by norm_num)
  refine ⟨J,jp,?_⟩
  intro a ha
  let F : Resolved → Period := fun y _ => criticalWeight a y
  have b : ∀ y, ‖F y‖ ≤ 1 * radiusAt a y ^ (-(3/2):ℝ) := by
    intro y
    rw [one_mul]
    apply (pi_norm_le_iff_of_nonneg (criticalWeight_pos ha.1 y).le).mpr
    intro i
    exact (Real.norm_of_nonneg (criticalWeight_pos ha.1 y).le).le
  have hi (i : Fin 3) : AEStronglyMeasurable (fun y => F y i) flatMeasure :=
    (criticalWeight_cont ha.1).aestronglyMeasurable
  have bd := (norm_le_pi_norm (moment F) 0).trans (get a ha 1 zero_le_one F hi b).2
  rw [one_mul] at bd
  exact (le_abs_self _).trans bd

theorem first_majorant (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    {g : GaugeMetric} {β : SmoothPotentialTriple} (step : M.SolvesBalanceStep g A originTriple β)
    (y : Resolved) :
    M.positiveTotal β y ≤ 36*(1-(M.wedgeDensity y).det)^2 + 9*(∑ b, magnitude (p b)^2)^2 := by
  let d := 1-(M.wedgeDensity y).det
  let m := ∑ b, magnitude (p b)^2
  have entry (i j) : (M.axisGram A y i j - (1:Mat) i j)^2 ≤ (2*d+m)^2 := by
    have t := pow_le_pow_left₀ (abs_nonneg _) (M.axisGram_centered_bound h hn det i j y) 2
    rwa [sq_abs] at t
  have row (i) : M.positiveEnergy (β.val i) y ≤ (3/2)*(2*d+m)^2 := by
    have e := (M.energy_window h (β.val i) y (det y) le_rfl).2.trans
      (mul_le_mul_of_nonneg_left (step.first_row hn i y) (by norm_num))
    rw [Fin.sum_univ_three] at e
    linarith only [e,entry i 0,entry i 1,entry i 2]
  rw [positiveTotal,Fin.sum_univ_three]
  change _ ≤ 36*d^2 + 9*m^2
  linarith only [row 0,row 1,row 2,sq_nonneg (2*d-m)]

theorem first_weighted_integral (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    {g : GaugeMetric} {β : SmoothPotentialTriple} (step : M.SolvesBalanceStep g A originTriple β)
    {a H J : ℝ} (ha : 0 < a)
    (mass : (∫ y, criticalWeight a y ∂flatMeasure) ≤ J)
    (err : ∀ y, criticalWeight a y * |(M.wedgeDensity y).det-1| ≤ H) :
    let m := ∑ b, magnitude (p b)^2
    (∫ y, criticalWeight a y * M.positiveTotal β y ∂flatMeasure) ≤
      18 * H * m + 9*m^2*J := by
  intro m
  let d (y) := 1-(M.wedgeDensity y).det
  obtain ⟨id,eq⟩ := M.det_integral h
  have ig : Integrable d flatMeasure := (integrable_const _).sub id
  have iw := (criticalWeight_cont ha).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have ip : Continuous (M.positiveTotal β) := continuous_finsetSum _ fun i _ =>
    M.positiveEnergy_continuous h (β.property i)
  have hi := ((criticalWeight_cont ha).mul ip).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have val : (∫ y, d y ∂flatMeasure) = m/2 := by
    unfold d m
    rw [integral_sub (integrable_const _) id,integral_const,probReal_univ,one_smul,eq]
    ring
  have major (y) : criticalWeight a y * M.positiveTotal β y ≤
      (36*H)*d y + (9*m^2)*criticalWeight a y := by
    have nn : 0 ≤ d y := sub_nonneg.mpr ((M.volume_point h y).2.1.trans (M.volume_point h y).2.2.1)
    have b := err y
    rw [abs_sub_comm,abs_of_nonneg nn] at b
    apply (mul_le_mul_of_nonneg_left (M.first_majorant h det hn step y)
      (criticalWeight_pos ha y).le).trans
    change criticalWeight a y * (36*(d y)^2 + 9*m^2) ≤ _
    change criticalWeight a y * d y ≤ H at b
    linarith only [mul_le_mul_of_nonneg_right b nn]
  have le := integral_mono hi ((ig.const_mul (36*H)).add (iw.const_mul (9*m^2))) major
  simp only [Pi.mul_apply,Pi.add_apply] at le
  rw [integral_add (ig.const_mul _) (iw.const_mul _),integral_const_mul,
    integral_const_mul,val] at le
  linarith only [le,mul_le_mul_of_nonneg_left mass (by positivity : (0:ℝ) ≤ 9*m^2)]

end Ricci5.Kummer.Forms.IndependentMarking
