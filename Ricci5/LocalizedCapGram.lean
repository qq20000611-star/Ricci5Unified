import Ricci5.CoreGramBounds
import Ricci5.CapPeriodProjection

/-! A nonnegative cutoff times the same fields gives a positive Gram contribution away
from the retained annulus. Only errors on that annulus enter the coercivity estimate. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Operator
namespace Ricci5.PeriodMoments
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def localize {S : Set X} (hS : MeasurableSet S) (q : Lp H 2 μ) : Lp H 2 μ :=
  ((Lp.memLp q).indicator hS).toLp _

omit [InnerProductSpace ℝ H] in
theorem localize_ae {S : Set X} (hS : MeasurableSet S) (q : Lp H 2 μ) :
    ⇑(localize hS q) =ᵐ[μ] S.indicator q := ((Lp.memLp q).indicator hS).coeFn_toLp

theorem localize_inner {S : Set X} (hS : MeasurableSet S) (q w : Lp H 2 μ) :
    ⟪localize hS q,localize hS w⟫_ℝ = ∫ x in S, ⟪q x,w x⟫_ℝ ∂μ := by
  rw [L2.inner_def, ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [localize_ae hS q, localize_ae hS w] with x hq hw
  rw [hq,hw]
  by_cases hx : x ∈ S <;> simp [hx]

theorem synthesize_ae (q : Fin 3 → Lp H 2 μ) (v : Coeff) :
    ⇑(synthesize q v) =ᵐ[μ] fun x => ∑ i, v i • q i x := by
  change ⇑(∑ i, v i • q i) =ᵐ[μ] _
  simp only [Fin.sum_univ_three]
  filter_upwards [Lp.coeFn_add (v 0 • q 0 + v 1 • q 1) (v 2 • q 2),
    Lp.coeFn_add (v 0 • q 0) (v 1 • q 1),
    Lp.coeFn_smul (v 0) (q 0), Lp.coeFn_smul (v 1) (q 1), Lp.coeFn_smul (v 2) (q 2)]
    with x hsum hadd h0 h1 h2
  simpa only [Pi.add_apply, Pi.smul_apply, hadd, h0, h1, h2] using hsum

/-- No size bound on q or on the positive part of the cutoff is required off S. -/
theorem core_energy_le {S : Set X} (hS : MeasurableSet S) (q m : Fin 3 → Lp H 2 μ)
    {χ : X → ℝ} (hn : 0 ≤ᵐ[μ] χ) (hone : ∀ x ∈ S, χ x = 1)
    (hm : ∀ i, ⇑(m i) =ᵐ[μ] fun x => χ x • q i x) (v : Coeff) :
    ‖synthesize (fun i => localize hS (q i)) v‖^2 ≤ v ⬝ᵥ (pairingMatrix q m).mulVec v := by
  rw [← real_inner_self_eq_norm_sq, synthesize_pairing, L2.inner_def, L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _)
  filter_upwards [synthesize_ae (fun i => localize hS (q i)) v, synthesize_ae q v, synthesize_ae m v,
    ae_all_iff.mpr (fun i => localize_ae hS (q i)), ae_all_iff.mpr hm, hn]
    with x hl hq hm' hloc hfield hpos
  rw [hl,hq,hm']
  have hsum : (∑ i, v i • m i x) = χ x • (∑ i, v i • q i x) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hfield i, smul_comm]
  rw [hsum, real_inner_smul_right, real_inner_self_eq_norm_sq]
  by_cases hx : x ∈ S
  · have eq (i : Fin 3) : localize hS (q i) x = q i x := (hloc i).trans (indicator_of_mem hx _)
    simp only [eq, real_inner_self_eq_norm_sq, hone x hx, one_mul, le_refl]
  · have eq (i : Fin 3) : localize hS (q i) x = 0 := (hloc i).trans (indicator_of_notMem hx _)
    simp only [eq, smul_zero, Finset.sum_const_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
      real_inner_self_eq_norm_sq]
    exact mul_nonneg hpos (sq_nonneg _)

theorem inverse_from_localized_modes {S : Set X} (hS : MeasurableSet S)
    (q m u : Fin 3 → Lp H 2 μ) {s : ℝ} (hs : 0 < s) (hg : pairingMatrix u u = s • (1 : PeriodMatrix))
    (herr : ∀ i, ‖localize hS (q i)-u i‖ ≤ Real.sqrt s/6)
    {χ : X → ℝ} (hn : 0 ≤ᵐ[μ] χ) (hone : ∀ x ∈ S, χ x = 1)
    (hm : ∀ i, ⇑(m i) =ᵐ[μ] fun x => χ x • q i x) :
    (pairingMatrix q m).det ≠ 0 ∧ ‖(pairingMatrix q m)⁻¹‖ ≤ 12/s := by
  have h := inverse_of_coercive (pairingMatrix q m) (d := s/4) (by positivity)
    (fun v => (close_core_lower _ u hs hg herr v).trans (core_energy_le hS q m hn hone hm v))
  convert h using 2
  ring

end Ricci5.PeriodMoments
namespace Ricci5.EguchiHanson.PeriodForm
open Ricci5.PeriodMoments

def shellReference {a : ℝ} (ha : 0 < a) (i : Fin 3) : RadialSpace a :=
  localize (measurableSet_Ioc (a := 2*a) (b := 3*a)) (materialLp ha (.one a) i)

theorem shellReference_matrix {a : ℝ} (ha : 0 < a) :
    pairingMatrix (shellReference ha) (shellReference ha) = shellMass • (1 : PeriodMatrix) := by
  ext i j
  change ⟪shellReference ha i,shellReference ha j⟫_ℝ = _
  unfold shellReference
  rw [localize_inner]
  have hpair : (fun r => ⟪materialLp ha (.one a) i r,materialLp ha (.one a) j r⟫_ℝ) =ᵐ[volume.restrict (Ioi a)]
      fun r => if i=j then radialEnergy a r else 0 := by
    filter_upwards [(materialMode_memLp ha (.one a) i).coeFn_toLp, (materialMode_memLp ha (.one a) j).coeFn_toLp,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hi hj hr
    change (materialLp ha (.one a) i) r = (1:ℝ) • materialMode a i r at hi
    change (materialLp ha (.one a) j) r = (1:ℝ) • materialMode a j r at hj
    rw [hi,hj,one_smul,one_smul,materialMode_inner ha hr]
  rw [integral_congr_ae (ae_restrict_of_ae hpair), Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (2*a) (3*a) ⊆ Ioi a from fun _ hr => by change a < _; linarith [hr.1])]
  by_cases h : i=j
  · simp only [if_pos h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one]
    rw [← intervalIntegral.integral_of_le (by linarith : 2*a ≤ 3*a), shell_integral ha]
  · simp [h]

/-- A single actual annulus suffices for a cutoff times the same three test fields. -/
theorem shell_inverse {a : ℝ} (ha : 0 < a)
    {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set X} (hS : MeasurableSet S) (J : RadialSpace a →ₗᵢ[ℝ] Lp E 2 μ)
    (q m : Fin 3 → Lp E 2 μ)
    (err : ∀ i, ‖localize hS (q i)-J (shellReference ha i)‖ ≤ Real.sqrt shellMass/6)
    {χ : X → ℝ} (hn : 0 ≤ᵐ[μ] χ) (hone : ∀ x ∈ S, χ x = 1)
    (hm : ∀ i, ⇑(m i) =ᵐ[μ] fun x => χ x • q i x) :
    (pairingMatrix q m).det ≠ 0 ∧ ‖(pairingMatrix q m)⁻¹‖ ≤ 12/shellMass := by
  apply inverse_from_localized_modes hS q m (fun i => J (shellReference ha i)) shellMass_pos _ err hn hone hm
  ext i j
  change ⟪J _,J _⟫_ℝ = _
  rw [J.inner_map_map]
  exact congrArg (fun A : PeriodMatrix => A i j) (shellReference_matrix ha)

end Ricci5.EguchiHanson.PeriodForm
