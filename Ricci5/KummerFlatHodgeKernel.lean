import Ricci5.KummerFlatShape
import Ricci5.KummerTips
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On the actual four-torus covering the flat Kummer quotient, an odd L²
one-form solving (d*,d⁺)u=0 distributionally on the whole torus vanishes.
The tests differentiate along Euclidean axes, which can generate nonclosed flows. -/
noncomputable section
open Function MeasureTheory UnitAddTorus Real
namespace Ricci5.Kummer.FlatHodge

local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Frequencies := Fin 4 → ℤ
abbrev OneForm := Fin 4 → Lp ℂ 2 (volume : Measure Torus)

/-- Divergence and twice the three self-dual components of the exterior
derivative. The overall signs have no effect on the kernel. -/
def equations (b : Fin 4 → Fin 4 → ℂ) : Fin 4 → ℂ := ![
  b 0 0+b 1 1+b 2 2+b 3 3, b 0 1-b 1 0+b 2 3-b 3 2,
  b 0 2-b 2 0+b 3 1-b 1 3, b 0 3-b 3 0+b 1 2-b 2 1]

/-- Test each coefficient against the coordinate derivatives of an arbitrary
smooth periodic test function. -/
def WeakKernel (u : OneForm) : Prop :=
  ∀ (φ : C(Torus,ℂ)) (dφ : Fin 4 → C(Torus,ℂ)),
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 4 → ℝ => φ (wrap y)) →
    (∀ (i : Fin 4) (x : Torus), HasDerivAt
      (fun t : ℝ => φ (x+wrap (t • (Pi.single i 1 : Hopf.Source)))) (dφ i x) 0) →
    equations (fun i j => ∫ x : Torus, dφ i x * (u j) x)=0

private theorem symbol_injective {k : Fin 4 → ℝ} (hk : k≠0) {v : Fin 4 → ℂ}
    (h : equations (fun i j => (k i : ℂ)*v j)=0) : v=0 := by
  let c := fun i : Fin 4 => (k i : ℂ)
  let q := (c 0)^2+(c 1)^2+(c 2)^2+(c 3)^2
  have hq : q≠0 := by
    have hn : k 0^2+k 1^2+k 2^2+k 3^2≠0 := by
      intro he
      apply hk
      have hs (i : Fin 4) : k i=0 := by
        apply sq_eq_zero_iff.mp
        fin_cases i <;> dsimp <;> linarith [sq_nonneg (k 0),sq_nonneg (k 1),sq_nonneg (k 2),sq_nonneg (k 3)]
      exact funext hs
    dsimp [q,c]
    exact_mod_cast hn
  have h₀ : c 0*v 0+c 1*v 1+c 2*v 2+c 3*v 3=0 := congrFun h 0
  have h₁ : c 0*v 1-c 1*v 0+c 2*v 3-c 3*v 2=0 := congrFun h 1
  have h₂ : c 0*v 2-c 2*v 0+c 3*v 1-c 1*v 3=0 := congrFun h 2
  have h₃ : c 0*v 3-c 3*v 0+c 1*v 2-c 2*v 1=0 := congrFun h 3
  funext i
  change v i=0
  apply mul_left_cancel₀ hq
  rw [mul_zero]
  fin_cases i
  · change q*v 0=0
    dsimp only [q]
    linear_combination c 0*h₀-c 1*h₁-c 2*h₂-c 3*h₃
  · change q*v 1=0
    dsimp only [q]
    linear_combination c 1*h₀+c 0*h₁+c 3*h₂-c 2*h₃
  · change q*v 2=0
    dsimp only [q]
    linear_combination c 2*h₀-c 3*h₁+c 0*h₂+c 1*h₃
  · change q*v 3=0
    dsimp only [q]
    linear_combination c 3*h₀+c 2*h₁-c 1*h₂+c 0*h₃

private theorem mode_add (k : Frequencies) (x y : Torus) :
    mFourier k (x+y)=mFourier k x*mFourier k y := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,smul_add,
    AddCircle.toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]

/-- Coordinates of the covector dual to a character in an orthonormal frame. -/
def dualFrequency (k : Frequencies) (i : Fin 4) : ℝ :=
  ∑ j, (k j : ℝ) * toBasis (Pi.single i 1) j

theorem dualFrequency_ne {k : Frequencies} (hk : k ≠ 0) : dualFrequency k ≠ 0 := by
  let W : Hopf.Source →ₗ[ℝ] ℝ := ∑ j : Fin 4,
    (k j : ℝ) • (LinearMap.proj j : Hopf.Source →ₗ[ℝ] ℝ)
  have val (x : Hopf.Source) : W x = ∑ j, (k j:ℝ) * x j := by
    simp [W,LinearMap.sum_apply]
  intro e
  have vanish (x : Hopf.Source) : W (toBasis x) = 0 := by
    have dec : x = ∑ i, x i • (Pi.single i 1 : Hopf.Source) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [dec,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have z : W (toBasis (Pi.single i 1)) = 0 := (val _).trans (congrFun e i)
    rw [map_smul,map_smul,z,smul_zero]
  apply hk
  funext i
  have v := vanish (toBasis.symm (Pi.single i 1))
  rw [ContinuousLinearEquiv.apply_symm_apply,val] at v
  simpa [Pi.single_apply] using v

private def factor : ℂ := -2*(Real.pi:ℂ)*Complex.I

private def testGradient (k : Frequencies) (i : Fin 4) : C(Torus,ℂ) :=
  (factor*(dualFrequency k i:ℂ)) • mFourier (-k)

private theorem test_smooth (k : Frequencies) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 4 → ℝ => mFourier (-k) (fun j => (y j : UnitAddCircle))) := by
  simp only [mFourier,ContinuousMap.coe_mk,fourier_coe_apply,Complex.ofReal_one,div_one]
  apply contDiff_prod
  intro i _
  exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)))

private theorem mode_axis (k : Frequencies) (i : Fin 4) (t : ℝ) :
    mFourier (-k) (wrap (t • (Pi.single i 1 : Hopf.Source))) =
      Complex.exp (factor * (dualFrequency k i : ℂ) * t) := by
  simp only [mFourier,ContinuousMap.coe_mk,wrap,basisWrap,map_smul,Pi.smul_apply,
    smul_eq_mul,fourier_coe_apply,Complex.ofReal_one,div_one,← Complex.exp_sum]
  congr 1
  simp only [dualFrequency,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,
    Finset.mul_sum,Finset.sum_mul,Pi.neg_apply,Int.cast_neg,factor]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem test_derivative (k : Frequencies) (i : Fin 4) (x : Torus) :
    HasDerivAt (fun t : ℝ => mFourier (-k) (x+wrap (t • (Pi.single i 1 : Hopf.Source))))
      (testGradient k i x) 0 := by
  simp_rw [mode_add,mode_axis]
  have hh := (((hasDerivAt_id (0:ℝ)).ofReal_comp.const_mul
    (factor * (dualFrequency k i : ℂ))).cexp).const_mul (mFourier (-k) x)
  convert hh using 1 <;> simp [testGradient,smul_eq_mul] <;> ring

theorem nonzero_frequency {u : OneForm} (hu : WeakKernel u) {k : Frequencies} (hk : k≠0) :
    (fun j => mFourierCoeff (u j) k)=0 := by
  let v := fun j => mFourierCoeff (u j) k
  have h := hu (mFourier (-k)) (testGradient k) ((test_smooth k).comp toBasis.contDiff) (test_derivative k)
  have hi (i j : Fin 4) :
      (∫ x : Torus, testGradient k i x*(u j) x)=factor*((dualFrequency k i:ℂ)*v j) := by
    change (∫ x : Torus, (factor*(dualFrequency k i : ℂ)*mFourier (-k) x)*(u j) x)=_
    simp_rw [mul_assoc]
    rw [integral_const_mul,integral_const_mul]
    rfl
  simp_rw [hi] at h
  have hfac : factor≠0 := by simp [factor,Real.pi_ne_zero,Complex.I_ne_zero]
  apply symbol_injective (dualFrequency_ne hk)
  funext i
  have h' := congrFun h i
  have he : equations (fun i j => factor*((dualFrequency k i:ℂ)*v j)) i=
      factor*equations (fun i j => (dualFrequency k i:ℂ)*v j) i := by fin_cases i <;> simp [equations] <;> ring
  exact (mul_eq_zero.mp (he ▸ h')).resolve_left hfac

/-- Inversion-invariant one-forms have odd coefficients in the product flat
coframe. Oddness kills the constant term, and the first-order equations kill
every other Fourier coefficient. -/
theorem odd_kernel_zero {u : OneForm} (hu : WeakKernel u)
    (hodd : ∀ j, (fun x : Torus => (u j) (-x)) =ᵐ[volume] (fun x => -(u j) x)) : u=0 := by
  funext j
  have hz (k : Frequencies) : mFourierCoeff (u j) k=0 := by
    by_cases hk : k=0
    · subst k
      letI : (volume : Measure UnitAddCircle).IsNegInvariant :=
        Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
      have h := integral_congr_ae (hodd j)
      rw [integral_neg_eq_self,integral_neg] at h
      simp only [mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul]
      linear_combination h/2
    · exact congrFun (nonzero_frequency hu hk) j
  have h := UnitAddTorus.hasSum_mFourier_series_L2 (u j)
  simp only [hz,zero_smul] at h
  exact h.unique hasSum_zero

end Ricci5.Kummer.FlatHodge

