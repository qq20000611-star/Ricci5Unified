import Ricci5.KummerB3HKJets
import Ricci5.KummerB3GraphJets

/-! # Identifying strong L² derivatives by pointwise differentiation -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator

namespace FormSpace
variable (F : FormSpace μ H)

theorem ext_ae {u v : H} (e : F.val u =ᵐ[μ] F.val v) : u = v := by
  have h : ⟪u-v,u-v⟫ = 0 := by
    rw [F.eval]
    refine Eq.trans (integral_congr_ae ?_) (integral_zero X ℝ)
    filter_upwards [F.sub u v,e] with x hx he
    simp [hx,he,pair,tensorPair]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)

theorem self_norm (u : H) :
    eLpNorm (fun x => pair (F.val u x) (F.val u x)) 1 μ = ENNReal.ofReal (‖u‖^2) := by
  have pos (x) : 0 ≤ pair (F.val u x) (F.val u x) :=
    div_nonneg (pair_self_nonneg _) (by norm_num)
  rw [← real_inner_self_eq_norm_sq,F.eval,eLpNorm_one_eq_lintegral_enorm (F.integrable u u).1,
    ofReal_integral_eq_lintegral_ofReal (F.integrable u u) (.of_forall pos)]
  exact lintegral_congr (fun x => Real.enorm_eq_ofReal (pos x))

theorem slope_ae {u : ℝ → H} {f : ℝ → X → Mat} {t s : ℝ}
    (a : F.val (u t) =ᵐ[μ] f t) (b : F.val (u s) =ᵐ[μ] f s) (v : H) :
    F.val (slope u t s - v) =ᵐ[μ] fun x =>
      slope (fun r => f r x) t s - F.val v x := by
  simp only [slope_def_module]
  filter_upwards [F.sub ((s-t)⁻¹ • (u s-u t)) v,F.smul (s-t)⁻¹ (u s-u t),
    F.sub (u s) (u t),a,b] with x h j k p q
  simp only [h,j,k,p,q]

/-- For an arbitrary strong derivative in L², the smooth pointwise
formula agrees almost everywhere. We only pass to a sequence after
obtaining convergence of squared errors in L¹. -/
theorem derivative {u : ℝ → H} {v : H} {t : ℝ} {f : ℝ → X → Mat} {g : X → Mat}
    (h : HasDerivAt u v t) (a : ∀ᶠ s in 𝓝 t, F.val (u s) =ᵐ[μ] f s)
    (d : ∀ x i j, HasDerivAt (fun r => f r x i j) (g x i j) t) :
    F.val v =ᵐ[μ] g := by
  let E (s) := slope u t s - v
  let D (s) (x) := pair (F.val (E s) x) (F.val (E s) x)
  have te : Tendsto E (𝓝[≠] t) (𝓝 0) := by
    simpa [E] using (hasDerivAt_iff_tendsto_slope.mp h).sub_const v
  have td : TendstoInMeasure μ D (𝓝[≠] t) 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    simp only [sub_zero,D,F.self_norm]
    simpa using ENNReal.tendsto_ofReal (te.norm.pow 2)
  obtain ⟨s,hs,lim⟩ := td.exists_seq_tendsto_ae'
  have rep : ∀ᵐ x ∂μ, ∀ n : ℕ, F.val (u (s n)) =ᵐ[μ] f (s n) →
      F.val (E (s n)) x = slope (fun r => f r x) t (s n) - F.val v x := by
    rw [ae_all_iff]
    intro n
    by_cases e : F.val (u (s n)) =ᵐ[μ] f (s n)
    · exact (F.slope_ae a.self_of_nhds e v).mono fun _ hx _ => hx
    · simp [e]
  filter_upwards [lim,rep] with x hx hr
  ext i j
  have hu := ((hasDerivAt_iff_tendsto_slope.mp (d x i j)).comp hs).sub_const (F.val v x i j)
  have hl : (g x i j - F.val v x i j)^2 ≤ 0*2 := by
    refine le_of_tendsto_of_tendsto (hu.pow 2) (hx.mul_const 2) ?_
    filter_upwards [(hs.mono_right nhdsWithin_le_nhds).eventually a] with n hn
    have r := entry_le (F.val (E (s n)) x) i j
    rw [hr n hn] at r
    simp only [D,pair,hr n hn,div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
    simpa only [Function.comp_apply,slope_def_field,slope_def_module,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,div_eq_inv_mul] using r
  nlinarith [sq_nonneg (g x i j - F.val v x i j)]

end FormSpace
end Ricci5.Kummer.Projection.Tensor
