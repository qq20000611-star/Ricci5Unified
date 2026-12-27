import Ricci5.HeatEnergy

/-! Initial Sobolev control of the five-dimensional W-functional. Here the
usual dimension-dependent additive constant in Perelman's W is omitted. -/

noncomputable section
open MeasureTheory Set
namespace Ricci5

def sobolevMoment {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  ∫ x, f x ^ (10/3 : ℝ) ∂μ

private theorem entropy_sobolev_tangent {u b : ℝ} (hu : 0 ≤ u) (hb : 0 < b) :
    (4/3 : ℝ)*(u^2*Real.log u) - Real.log b*u^2 ≤ u ^ (10/3 : ℝ)/b-u^2 := by
  obtain rfl | hu := hu.eq_or_lt
  · norm_num
  have hpow : u ^ (4/3 : ℝ)*u^2 = u ^ (10/3 : ℝ) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu]; norm_num
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos hu (4/3 : ℝ)) hb)
  rw [Real.log_div (Real.rpow_pos_of_pos hu _).ne' hb.ne', Real.log_rpow hu] at h
  have ht := mul_le_mul_of_nonneg_right h (sq_nonneg u)
  have hu' : (u ^ (4/3 : ℝ)/b)*u^2 = u ^ (10/3 : ℝ)/b := by
    rw [div_mul_eq_mul_div, hpow]
  simp only [sub_mul, one_mul, hu'] at ht
  linarith only [ht]

theorem HeatTest.sobolevMoment_pos {X : Type*} [MeasurableSpace X] {μ : Measure X} {f R : X → ℝ}
    (test : HeatTest μ R f) (hi : Integrable (fun x => f x ^ (10/3 : ℝ)) μ) :
    0 < sobolevMoment μ f := by
  have hn := test.nonneg.mono fun x hx => Real.rpow_nonneg hx (10/3 : ℝ)
  by_contra! h
  have heq := le_antisymm h (integral_nonneg_of_ae hn)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp heq
  apply test.positive_mass.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [test.nonneg, hzero] with x hx hpow
  exact (Real.rpow_eq_zero hx (by norm_num : (10/3 : ℝ) ≠ 0)).mp hpow

/-- Jensen's entropy upper bound for an unnormalized function, followed by
the initial Sobolev inequality at p = 10/3. -/
theorem entropy_of_initial_sobolev {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {R f : X → ℝ} {C D : ℝ} (test : HeatTest μ R f) (hC : 0 < C) (hD : 0 ≤ D)
    (hip : Integrable (fun x => f x ^ (10/3 : ℝ)) μ)
    (hSob : sobolevMoment μ f ^ (3/5 : ℝ) ≤ C*(squareMass μ f+D)) :
    normalizedEntropy μ f ≤ (5/2)*Real.log (C*(1+D/squareMass μ f)) := by
  let E := squareMass μ f
  let P := sobolevMoment μ f
  let I := ∫ x, f x^2 * Real.log (f x) ∂μ
  have hE : 0 < E := test.square_pos
  have hP : 0 < P := test.sobolevMoment_pos hip
  let b := P/E
  have hb : 0 < b := div_pos hP hE
  have ht := integral_mono_ae ((test.entropy_integrable.const_mul (4/3:ℝ)).sub
    (test.square_integrable.const_mul (Real.log b))) ((hip.div_const b).sub test.square_integrable)
      (test.nonneg.mono fun x hx => entropy_sobolev_tangent hx hb)
  simp only [Pi.sub_apply] at ht
  rw [integral_sub (test.entropy_integrable.const_mul _) (test.square_integrable.const_mul _),
    integral_sub (hip.div_const _) test.square_integrable, integral_const_mul, integral_const_mul,
    integral_div] at ht
  change (4/3 : ℝ)*I - Real.log b*E ≤ P/b-E at ht
  have hb' : P/b = E := by dsimp [b]; field_simp
  rw [hb', sub_self, show b = P/E from rfl, Real.log_div hP.ne' hE.ne'] at ht
  have hdiv : (4/3 : ℝ)*(I/E) ≤ Real.log P-Real.log E := by
    rw [← mul_div_assoc, div_le_iff₀ hE]; linarith only [ht]
  have hratio : P^(3/5 : ℝ)/E ≤ C*(1+D/E) := by
    apply (div_le_iff₀ hE).mpr
    convert hSob using 1
    change _ = C*(E+D)
    field_simp
  have hlog := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hP _) hE) hratio
  rw [Real.log_div (Real.rpow_pos_of_pos hP _).ne' hE.ne', Real.log_rpow hP] at hlog
  change 2*I/E-Real.log E ≤ _
  rw [mul_div_assoc]
  linarith only [hdiv, hlog]

/-- W in the f²/∫f² normalization, up to the constant -(5/2)log(4π)-5. -/
def scaleW {X : Type*} [MeasurableSpace X] (μ : Measure X) (R f : X → ℝ) (D σ : ℝ) : ℝ :=
  σ*(4*D+scalarPotential μ R f)/squareMass μ f -
    normalizedEntropy μ f - (5/2)*Real.log σ

def entropyAllowance (T κ C : ℝ) : ℝ := (4+κ)*(T+1)+(5/2)*Real.log C

theorem initial_W_lower {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {R f : X → ℝ} {C T D κ σ : ℝ} (test : HeatTest μ R f) (hC : 0 < C) (hD : 0 ≤ D)
    (hκ : 0 ≤ κ) (hR : ∀ x, -κ ≤ R x) (hσ : 0 < σ) (hσT : σ ≤ T+1)
    (hip : Integrable (fun x => f x ^ (10/3 : ℝ)) μ)
    (hSob : sobolevMoment μ f ^ (3/5 : ℝ) ≤ C*(squareMass μ f+D)) :
    -entropyAllowance T κ C ≤ scaleW μ R f D σ := by
  let E := squareMass μ f
  let d := D/E
  have hE : 0 < E := test.square_pos
  have hd : 0 ≤ d := div_nonneg hD hE.le
  have hplus : 0 < 1+d := by linarith
  have hent := entropy_of_initial_sobolev test hC hD hip hSob
  change normalizedEntropy μ f ≤ (5/2)*Real.log (C*(1+d)) at hent
  rw [Real.log_mul hC.ne' hplus.ne'] at hent
  have hp : -κ ≤ scalarPotential μ R f/E := (le_div_iff₀ hE).mpr (test.potential_lower hR)
  have hq : σ*(4*d-κ) ≤ σ*(4*D+scalarPotential μ R f)/E := by
    rw [mul_div_assoc, add_div, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hσ.le
    dsimp [d]; linarith only [hp]
  have hv := Real.log_le_sub_one_of_pos (mul_pos hσ hplus)
  rw [Real.log_mul hσ.ne' hplus.ne'] at hv
  have ht := mul_le_mul_of_nonneg_left hσT (by linarith : 0 ≤ 4+κ)
  unfold entropyAllowance scaleW
  change _ ≤ σ*(4*D+scalarPotential μ R f)/E - _ - _
  linarith only [ht, hq, hent, hv, hσ.le, mul_nonneg hσ.le hd]

end Ricci5
