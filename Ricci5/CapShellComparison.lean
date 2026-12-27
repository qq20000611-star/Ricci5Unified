import Ricci5.DiagonalCapProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Physical shell errors and nested cutoffs on the prototype slice. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace Matrix.Norms.Operator
namespace Ricci5.PeriodMoments
variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem localize_sub {S : Set X} (hs : MeasurableSet S) (q u : Lp E 2 μ) :
    localize hs (q-u) = localize hs q-localize hs u := by
  apply Lp.ext
  filter_upwards [localize_ae hs (q-u),Lp.coeFn_sub q u, Lp.coeFn_sub (localize hs q) (localize hs u),
    localize_ae hs q,localize_ae hs u] with x h hsub hloc hq hu
  by_cases hx : x∈S <;> simp_all

omit [InnerProductSpace ℝ E] in
theorem localize_eq_of_vanishing {S : Set X} (hs : MeasurableSet S) (u : Lp E 2 μ)
    (hz : ∀ᵐ x ∂μ, x ∉ S → u x = 0) : localize hs u = u := by
  apply Lp.ext
  filter_upwards [localize_ae hs u,hz] with x hx h
  rw [hx]
  by_cases hS : x∈S <;> simp_all

/-- A physical L∞ error δ a⁻² over four-volume at most V a⁴ costs at most Vδ² in squared L². -/
theorem localized_error_sq {S : Set X} (hs : MeasurableSet S) (hfin : μ S ≠ ⊤)
    (q u : Lp E 2 μ) {a δ V : ℝ} (ha : 0 < a) (hvol : μ.real S ≤ V*a^4)
    (herr : ∀ᵐ x ∂μ.restrict S, ‖q x-u x‖ ≤ δ/a^2) :
    ‖localize hs q-localize hs u‖^2 ≤ V*δ^2 := by
  rw [← localize_sub, ← real_inner_self_eq_norm_sq, localize_inner]
  calc
    _ ≤ ∫ _ in S, (δ/a^2)^2 ∂μ := by
      apply integral_mono_ae (μ := μ.restrict S) (L2.integrable_inner (𝕜 := ℝ) (q-u) (q-u)).integrableOn
        (integrableOn_const (C := (δ/a^2)^2) hfin)
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub q u),herr] with x hx he
      rw [real_inner_self_eq_norm_sq,hx,Pi.sub_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) he 2
    _ = μ.real S*(δ/a^2)^2 := by simp [smul_eq_mul]
    _ ≤ (V*a^4)*(δ/a^2)^2 := mul_le_mul_of_nonneg_right hvol (sq_nonneg _)
    _ = _ := by field_simp [ha.ne']

/-- The test cutoff disappears on the support of the insertion. -/
theorem nested_cutoffs {q m : Lp E 2 μ} {Z : X → E} {innerCut outerCut : X → ℝ}
    (hq : ⇑q =ᵐ[μ] fun x => outerCut x • Z x) (hm : ⇑m =ᵐ[μ] fun x => innerCut x • Z x)
    (hnest : ∀ᵐ x ∂μ, innerCut x ≠ 0 → outerCut x=1) :
    ⇑m =ᵐ[μ] fun x => innerCut x • q x := by
  filter_upwards [hq,hm,hnest] with x hq' hm' hnest'
  by_cases hz : innerCut x=0 <;> simp [hq',hm',hz,hnest']

/-- In particular this applies to the outer radius a^(43/100). -/
theorem eventually_nested {β : ℝ} (hβ : β < 1) (C : ℝ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), C*a ≤ a^β/2 := by
  have hp : 0 < 1-β := by linarith
  have ht : Tendsto (fun x : ℝ => (2*C)*x^(1-β)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne',mul_zero] using
      (((Real.continuous_rpow_const hp.le).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds).const_mul (2*C)
  filter_upwards [ht.eventually_lt_const zero_lt_one,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a hc ha
  have hpos : 0 < a := ha
  have he : a^(1-β)*a^β = a := by rw [← Real.rpow_add hpos,sub_add_cancel,Real.rpow_one]
  have h := mul_le_mul_of_nonneg_right hc.le (Real.rpow_nonneg hpos.le β)
  rw [mul_assoc,he,one_mul] at h
  linarith

omit [MeasurableSpace X] in
theorem nested_on_support {a C β : ℝ} {r innerCut outerCut : X → ℝ}
    (hscale : C*a ≤ a^β/2) (hin : ∀ x, innerCut x≠0 → r x ≤ C*a)
    (hout : ∀ x, r x ≤ a^β/2 → outerCut x=1) :
    ∀ x, innerCut x≠0 → outerCut x=1 := fun x hx => hout x ((hin x hx).trans hscale)
end Ricci5.PeriodMoments

namespace Ricci5.Kummer.DiagonalFields
open PeriodMoments EguchiHanson.PeriodForm
variable {X H E : Type*} [MeasurableSpace X] {μ : Measure X} {C : CapOrbit μ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : DiagonalFields C H E)

/-- A test of the geometric error on the retained shell in physical volume.
The reference fields are embedded with the same density and vanish off the shell. -/
theorem global_inverse_from_pointwise {a δ V : ℝ} (ha : 0 < a) {S : Set X}
    (hS : MeasurableSet S) (hfin : (μ.restrict C.prototype) S ≠ ⊤)
    (hvol : (μ.restrict C.prototype).real S ≤ V*a^4) (hsmall : V*δ^2 ≤ shellMass/36)
    (J : RadialSpace a →ₗᵢ[ℝ] Lp H 2 (μ.restrict C.prototype))
    (hsupp : ∀ i, ∀ᵐ x ∂μ.restrict C.prototype, x ∉ S → J (shellReference ha i) x=0)
    (err : ∀ i, ∀ᵐ x ∂(μ.restrict C.prototype).restrict S,
      ‖P.localTest i x-J (shellReference ha i) x‖ ≤ δ/a^2)
    {χ : X → ℝ} (hn : 0 ≤ᵐ[μ.restrict C.prototype] χ) (hone : ∀ x ∈ S, χ x=1)
    (hm : ∀ i, ⇑(P.localInsert i) =ᵐ[μ.restrict C.prototype] fun x => χ x • P.localTest i x) :
    (pairingMatrix P.test P.insert).det ≠ 0 ∧ ‖(pairingMatrix P.test P.insert)⁻¹‖ ≤ 12/(16*shellMass) := by
  apply P.shell_inverse ha hS J _ hn hone hm
  intro i
  have hb := localized_error_sq hS hfin (P.localTest i) (J (shellReference ha i)) ha hvol (err i)
  rw [localize_eq_of_vanishing hS _ (hsupp i)] at hb
  nlinarith only [hb,hsmall,Real.sq_sqrt shellMass_pos.le,Real.sqrt_nonneg shellMass,
    norm_nonneg (localize hS (P.localTest i)-J (shellReference ha i))]

end Ricci5.Kummer.DiagonalFields
