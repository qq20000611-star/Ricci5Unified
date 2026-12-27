import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Sixth powers of the Ricci source on four-dimensional dyadic fibre shells. -/

noncomputable section
open MeasureTheory Filter
namespace Ricci5

/-- Singular part of the pointwise Ricci envelope. -/
def capEnvelope (a L b : ℝ) : ℝ := a^2 / L^2 * b ^ (-(12/5) : ℝ)

/-- Four-dimensional volume factor times the sixth power of the envelope. -/
def shellMass (a L b : ℝ) : ℝ := b^4 * (capEnvelope a L b)^6

theorem shellMass_formula {a L b : ℝ} (hb : 0 < b) :
    shellMass a L b = a^12 / L^12 * b ^ (-(52/5) : ℝ) := by
  have hbpow : b^4 * (b ^ (-(12/5) : ℝ))^6 = b ^ (-(52/5) : ℝ) := by
    rw [← Real.rpow_mul_natCast hb.le, ← Real.rpow_natCast b 4, ← Real.rpow_add hb]
    norm_num
  unfold shellMass capEnvelope
  rw [mul_pow, div_pow]
  calc
    _ = (a^12 / L^12) * (b^4 * (b ^ (-(12/5) : ℝ))^6) := by ring
    _ = _ := by rw [hbpow]

theorem dyadic_shell_identity {a L : ℝ} (ha : 0 < a) (j : ℕ) :
    shellMass a L (a*2^j) =
       (a ^ (8/5 : ℝ) / L^12) * ((2:ℝ) ^ (-(52/5) : ℝ))^j := by
  have hscale : a^12 * a ^ (-(52/5) : ℝ) = a ^ (8/5 : ℝ) := by
    rw [← Real.rpow_natCast a 12, ← Real.rpow_add ha]; norm_num
  have htwo : ((2:ℝ)^j) ^ (-(52/5) : ℝ) = ((2:ℝ) ^ (-(52/5) : ℝ))^j := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    rw [mul_comm (j:ℝ)]
  rw [shellMass_formula (by positivity), Real.mul_rpow ha.le (by positivity), htwo]
  rw [← hscale]
  ring

theorem dyadic_shell_sum {a L : ℝ} (ha : 0 < a) :
    HasSum (fun j : ℕ => shellMass a L (a*2^j))
      ((a ^ (8/5 : ℝ) / L^12) * (1 - (2:ℝ) ^ (-(52/5) : ℝ))⁻¹) := by
  simp_rw [dyadic_shell_identity ha]
  apply HasSum.mul_left
  exact hasSum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

/-- Covers also the borderline m = 15 where the net terminal power is zero. -/
theorem shell_scale_uniform {a L ρ A c : ℝ} {m : ℕ}
    (ha : 0 < a) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hA : 0 < A) (hc : 0 < c)
    (hm : 15 ≤ m) (hcap : a ≤ A*ρ^m) (hslow : c*ρ^2 ≤ L) :
    a ^ (8/5 : ℝ) / L^12 ≤ A ^ (8/5 : ℝ) / c^12 := by
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hslow
  have hpow : (ρ^m) ^ (8/5 : ℝ) ≤ (ρ^2)^12 := by
    rw [← Real.rpow_natCast_mul hρ.le, ← pow_mul, ← Real.rpow_natCast ρ]
    apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1
    have hm' : (15:ℝ) ≤ m := by exact_mod_cast hm
    norm_num
    linarith
  apply (div_le_div_iff₀ (pow_pos hL 12) (pow_pos hc 12)).mpr
  calc
    a ^ (8/5 : ℝ) * c^12 ≤ (A * ρ^m) ^ (8/5 : ℝ) * c^12 := by gcongr
    _ = A ^ (8/5 : ℝ) * ((ρ^m) ^ (8/5 : ℝ) * c^12) := by
      rw [Real.mul_rpow hA.le (by positivity)]; ring
    _ ≤ A ^ (8/5 : ℝ) * ((ρ^2)^12 * c^12) := by gcongr
    _ = A ^ (8/5 : ℝ) * (c*ρ^2)^12 := by ring
    _ ≤ _ := by gcongr

/-- A bound for a genuine Bochner integral on a shell, with the volume supplied by geometry. -/
theorem sixth_moment_on_shell {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℝ} {a L b V : ℝ}
    (hf : AEStronglyMeasurable f μ)
    (hpoint : ∀ᵐ x ∂μ, |f x| ≤ capEnvelope a L b)
    (hvolume : μ.real Set.univ ≤ V*b^4) :
    (∫ x, f x ^ 6 ∂μ) ≤ V * shellMass a L b := by
  have hdom : ∀ᵐ x ∂μ, f x ^ 6 ≤ capEnvelope a L b ^ 6 := by
    filter_upwards [hpoint] with x hx
    simpa [Even.pow_abs (by decide : Even 6)] using pow_le_pow_left₀ (abs_nonneg (f x)) hx 6
  have hi : Integrable (fun x => f x ^ 6) μ := by
    refine (integrable_const (capEnvelope a L b ^ 6)).mono' (hf.pow 6) ?_
    filter_upwards [hdom] with x hx
    rwa [Real.norm_of_nonneg (by positivity : 0 ≤ f x ^ 6)]
  calc
    _ ≤ ∫ _ : X, capEnvelope a L b ^ 6 ∂μ := integral_mono_ae hi (integrable_const _) hdom
    _ = μ.real Set.univ * (capEnvelope a L b)^6 := by simp [smul_eq_mul]
    _ ≤ V*b^4 * (capEnvelope a L b)^6 := by gcongr
    _ = _ := by unfold shellMass; ring

/-- The disjoint annuli provide the integral itself by countable additivity.
The per-slice integrability hypothesis is qualitative and carries no uniform bound. -/
theorem sixth_moment_on_dyadic_cap {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℝ} {a L V : ℝ} (ha : 0 < a)
    {S : ℕ → Set X} (hS : ∀ j, MeasurableSet (S j))
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hf : AEStronglyMeasurable f μ)
    (hfi : IntegrableOn (fun x => f x ^ 6) (⋃ j, S j) μ)
    (hpt : ∀ j, ∀ᵐ x ∂(μ.restrict (S j)), |f x| ≤ capEnvelope a L (a*2^j))
    (hvol : ∀ j, μ.real (S j) ≤ V*(a*2^j)^4) :
    (∫ x in ⋃ j, S j, f x ^ 6 ∂μ) ≤
      V*((a ^ (8/5 : ℝ)/L^12)*(1-(2:ℝ) ^ (-(52/5) : ℝ))⁻¹) := by
  apply hasSum_le _ (hasSum_integral_iUnion hS hdis hfi) ((dyadic_shell_sum ha).mul_left V)
  intro j
  exact sixth_moment_on_shell (μ.restrict (S j)) hf.restrict (hpt j)
    (by simpa only [measureReal_restrict_apply_univ] using hvol j)

private theorem sixth_power_le {w b e : ℝ} (hw : |w| ≤ b+e) :
    w^6 ≤ 64*(b^6+e^6) := by
  rcases le_total b e with h | h
  · have h₁ : |w| ≤ 2*e := by linarith
    have h₂ := pow_le_pow_left₀ (abs_nonneg w) h₁ 6
    rw [Even.pow_abs (by decide : Even 6), mul_pow] at h₂
    linarith [show 0 ≤ b^6 by positivity]
  · have h₁ : |w| ≤ 2*b := by linarith
    have h₂ := pow_le_pow_left₀ (abs_nonneg w) h₁ 6
    rw [Even.pow_abs (by decide : Even 6), mul_pow] at h₂
    linarith [show 0 ≤ e^6 by positivity]

/-- At most sixteen copies of the singular shell contribution. The regular
background is integrated over the fibre once, including the exterior. -/
theorem fibre_sixth_moment {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsFiniteMeasure μ] {f : Y → ℝ} {a L U V : ℝ} (ha : 0 < a) (hU : 0 ≤ U)
    (hf : AEStronglyMeasurable f μ) (hfi : Integrable (fun y => f y ^ 6) μ)
    (S : Fin 16 → ℕ → Set Y) (hs : ∀ i j, MeasurableSet (S i j))
    (hdis : ∀ i, Pairwise (fun j k => Disjoint (S i j) (S i k)))
    (hcaps : Pairwise (fun i i' => Disjoint (⋃ j, S i j) (⋃ j, S i' j)))
    (hpt : ∀ i j, ∀ᵐ y ∂(μ.restrict (S i j)), |f y| ≤ U + capEnvelope a L (a*2^j))
    (hvol : ∀ i j, μ.real (S i j) ≤ V*(a*2^j)^4)
    (hext : ∀ᵐ y ∂(μ.restrict (⋃ i, ⋃ j, S i j)ᶜ), |f y| ≤ U) :
    (∫ y, f y ^ 6 ∂μ) ≤ 64*(U^6*μ.real Set.univ +
      16*V*((a ^ (8/5 : ℝ)/L^12)*(1-(2:ℝ) ^ (-(52/5) : ℝ))⁻¹)) := by
  let excess (y : Y) := max (|f y|-U) 0
  have hex0 (y : Y) : 0 ≤ excess y := le_max_right _ _
  have hexle (y : Y) : excess y ≤ |f y| :=
    max_le (by linarith) (abs_nonneg _)
  have hexm : AEStronglyMeasurable excess μ :=
    (show Continuous (fun r : ℝ => max (|r|-U) 0) from
      (continuous_abs.sub continuous_const).max continuous_const).comp_aestronglyMeasurable hf
  have hexi : Integrable (fun y => excess y ^ 6) μ := by
    apply hfi.mono' (hexm.pow 6)
    filter_upwards with y
    change ‖excess y ^ 6‖ ≤ f y ^ 6
    rw [Real.norm_of_nonneg (pow_nonneg (hex0 y) _), ← Even.pow_abs (by decide : Even 6) (f y)]
    exact pow_le_pow_left₀ (hex0 _) (hexle _) _
  have hexcap (i : Fin 16) (j : ℕ) :
      ∀ᵐ y ∂(μ.restrict (S i j)), |excess y| ≤ capEnvelope a L (a*2^j) := by
    filter_upwards [hpt i j] with y hy
    rw [abs_of_nonneg (hex0 y)]
    apply max_le (by linarith)
    unfold capEnvelope
    positivity
  have hmcap (i : Fin 16) := sixth_moment_on_dyadic_cap μ ha (hs i) (hdis i)
    hexm hexi.integrableOn (hexcap i) (hvol i)
  have hout : (∫ y in (⋃ i, ⋃ j, S i j)ᶜ, excess y^6 ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hext] with y hy
    simp [excess, max_eq_right (sub_nonpos.mpr hy)]
  have hcapmeas (i : Fin 16) : MeasurableSet (⋃ j, S i j) := MeasurableSet.iUnion (hs i)
  have hsum : (∫ y, excess y^6 ∂μ) ≤
      16*V*((a ^ (8/5 : ℝ)/L^12)*(1-(2:ℝ) ^ (-(52/5) : ℝ))⁻¹) := by
    rw [← integral_add_compl (MeasurableSet.iUnion hcapmeas) hexi, hout, add_zero,
        integral_iUnion_fintype hcapmeas hcaps (fun _ => hexi.integrableOn)]
    calc
      _ ≤ ∑ _ : Fin 16, V*((a ^ (8/5 : ℝ)/L^12)*(1-(2:ℝ) ^ (-(52/5) : ℝ))⁻¹) :=
        Finset.sum_le_sum (fun i _ => hmcap i)
      _ = _ := by simp; ring
  calc
    _ ≤ ∫ y, 64*((fun _ : Y => U^6) y + excess y^6) ∂μ := by
      apply integral_mono hfi (((integrable_const _).add hexi).const_mul _)
      intro y
      exact sixth_power_le (by dsimp [excess]; linarith [le_max_left (|f y|-U) 0])
    _ = 64*(U^6*μ.real Set.univ + ∫ y, excess y^6 ∂μ) := by
      rw [integral_const_mul, integral_add (integrable_const _) hexi, integral_const, smul_eq_mul,
        mul_comm (μ.real Set.univ)]
    _ ≤ _ := by gcongr

/-- Integrate a uniform fourth-dimensional fibre estimate over the axial circle
using an explicit disintegration identity and upper bound on the lapse. -/
theorem sixth_moment_from_fibres {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Z) [IsFiniteMeasure ν] (ric : X → ℝ) (mass lapse : Z → ℝ)
    {Q N : ℝ} (hm : ∀ᵐ z ∂ν, 0 ≤ mass z ∧ mass z ≤ Q)
    (hN : ∀ᵐ z ∂ν, 0 ≤ lapse z ∧ lapse z ≤ N)
    (hmeas : AEStronglyMeasurable (fun z => lapse z * mass z) ν)
    (hdisintegration : (∫ x, (ric x)^6 ∂μ) = ∫ z, lapse z * mass z ∂ν) :
    (∫ x, (ric x)^6 ∂μ) ≤ ν.real Set.univ * (N*Q) := by
  have hdom : ∀ᵐ z ∂ν, ‖lapse z * mass z‖ ≤ N*Q := by
    filter_upwards [hm, hN] with z hz hL
    rw [Real.norm_of_nonneg (mul_nonneg hL.1 hz.1)]
    exact mul_le_mul hL.2 hz.2 hz.1 (hL.1.trans hL.2)
  have hi := (integrable_const (N*Q)).mono' hmeas hdom
  rw [hdisintegration]
  calc
    _ ≤ ∫ _ : Z, N*Q ∂ν := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [hdom] with z hz
      exact (le_abs_self _).trans hz
    _ = _ := by simp [smul_eq_mul]

end Ricci5
