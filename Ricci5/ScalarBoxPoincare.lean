import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! Local Poincaré estimates for functions on coordinate boxes, starting
from the fundamental theorem of calculus on the unit interval. -/
noncomputable section
open Set MeasureTheory Function
open scoped unitInterval
namespace Ricci5.ScalarBox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem compact_int {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    {f : A → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem continuous_mean {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace B] [MeasurableSpace B] [BorelSpace B] (ν : Measure B) [IsFiniteMeasure ν]
    {g : A → B → ℝ} (h : Continuous (uncurry g)) : Continuous (fun a => ∫ b, g a b ∂ν) := by
  exact continuousOn_univ.mp (continuousOn_integral_of_compact_support (μ:=ν) (k:=(univ:Set B))
    isCompact_univ h.continuousOn (by simp))

private theorem integral_square_ge_mean_square {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (g : A → ℝ) (hg : Continuous g) : (∫ x, g x ∂μ)^2≤∫ x, (g x)^2 ∂μ := by
  let m := ∫ x, g x ∂μ
  have nn := integral_nonneg (μ:=μ) (f:=fun x => (g x-m)^2) (fun x : A => sq_nonneg (g x-m))
  have ex (x : A) : (g x-m)^2=(g x)^2-g x*(2*m)+m^2 := by ring
  simp_rw [ex] at nn
  rw [integral_add (compact_int μ ((hg.fun_pow 2).fun_sub (hg.fun_mul (continuous_const (y:=2*m))))) (integrable_const _),
    integral_sub (compact_int μ (hg.fun_pow 2)) ((compact_int μ hg).mul_const _),
    integral_mul_const,integral_const] at nn
  simp at nn
  change m^2≤_
  change 0≤(∫ x, (g x)^2 ∂μ)-m*(2*m)+m^2 at nn
  linarith

theorem interval_pair (f : ℝ → E) (hf : ContDiff ℝ 1 f) (x y : I) :
    ‖f x-f y‖^2≤∫ t : I, ‖deriv f t‖^2 := by
  have diff := hf.differentiable (by norm_num)
  have der := hf.continuous_deriv (by norm_num)
  have ordered (u v : I) (huv : (u:ℝ)≤v) : ‖f v-f u‖≤∫ t : I, ‖deriv f t‖ := by
    have hft := intervalIntegral.integral_deriv_eq_sub (a:=(u:ℝ)) (b:=(v:ℝ))
      (fun z _ => diff z) (der.intervalIntegrable _ _)
    rw [←hft]
    rw [show (∫ t : I, ‖deriv f t‖)=∫ t in (0:ℝ)..1, ‖deriv f t‖ by
      rw [unitInterval.volume_def,integral_subtype_comap (μ:=(volume : Measure ℝ)) measurableSet_Icc (fun t : ℝ => ‖deriv f t‖),
        intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Icc_eq_integral_Ioc]]
    exact (intervalIntegral.norm_integral_le_integral_norm huv).trans
      (intervalIntegral.integral_mono_interval u.property.1 huv v.property.2
        (Filter.Eventually.of_forall fun t => norm_nonneg _) (der.norm.intervalIntegrable _ _))
  have bound : ‖f x-f y‖≤∫ t : I, ‖deriv f t‖ := by
    rcases le_total (y:ℝ) (x:ℝ) with h|h
    · exact ordered y x h
    · rw [norm_sub_rev]; exact ordered x y h
  exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans
    (integral_square_ge_mean_square volume _ (der.norm.comp continuous_subtype_val))

/-- Mean square oscillation of a function at two independent points. -/
def oscillation {A : Type*} [MeasurableSpace A] (μ : Measure A) (f : A → E) : ℝ :=
  ∫ x, ∫ y, ‖f x-f y‖^2 ∂μ ∂μ

theorem interval_oscillation (f : ℝ → E) (hf : ContDiff ℝ 1 f) :
    oscillation volume (fun t : I => f t)≤∫ t : I, ‖deriv f t‖^2 := by
  let G (x y : I) := ‖f x-f y‖^2
  have cont : Continuous (uncurry G) := ((hf.continuous.comp (continuous_subtype_val.comp continuous_fst)).sub
    (hf.continuous.comp (continuous_subtype_val.comp continuous_snd))).norm.pow 2
  have row (x : I) : (∫ y : I, G x y)≤∫ t : I, ‖deriv f t‖^2 := by
    simpa using integral_mono (compact_int volume (cont.comp (continuous_const.prodMk continuous_id)))
      (integrable_const (∫ t : I, ‖deriv f t‖^2)) (interval_pair f hf x)
  simpa [oscillation,G] using integral_mono (compact_int volume (continuous_mean volume cont))
    (integrable_const (∫ t : I, ‖deriv f t‖^2)) row

section Product
variable {A B : Type*} [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B]
  [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
  (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem pair_square {x y z : E} : ‖x-z‖^2≤2*(‖x-y‖^2+‖y-z‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (show ‖x-z‖≤‖x-y‖+‖y-z‖ by simpa only [dist_eq_norm] using dist_triangle x y z) 2
  nlinarith [sq_nonneg (‖x-y‖-‖y-z‖)]

private theorem average_coordinates (F : A×B → ℝ) (hF : Continuous F) :
    (∫ p, F p ∂μ.prod ν)=∫ a, ∫ b, F (a,b) ∂ν ∂μ :=
  integral_prod _ (compact_int _ hF)

private theorem swap_coordinates (F : A → B → ℝ) (hF : Continuous (uncurry F)) :
    (∫ a, ∫ b, F a b ∂ν ∂μ)=∫ b, ∫ a, F a b ∂μ ∂ν :=
  integral_integral_swap (compact_int _ hF)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Tensorization of the local two-point estimate. The constant is
independent of the two probability measures on their compact domains. -/
theorem product_oscillation (f : A×B → E) (hf : Continuous f) :
    oscillation (μ.prod ν) f≤2*((∫ b, oscillation μ (fun a => f (a,b)) ∂ν)+
      ∫ a, oscillation ν (fun b => f (a,b)) ∂μ) := by
  let g (p q : A×B) := ‖f p-f (q.1,p.2)‖^2
  let k (p q : A×B) := ‖f (q.1,p.2)-f q‖^2
  have hg : Continuous (uncurry g) := by change Continuous (fun p : (A×B)×(A×B) => ‖f p.1-f (p.2.1,p.1.2)‖^2); fun_prop
  have hk : Continuous (uncurry k) := by change Continuous (fun p : (A×B)×(A×B) => ‖f (p.2.1,p.1.2)-f p.2‖^2); fun_prop
  have h0 : Continuous (fun p : (A×B)×(A×B) => ‖f p.1-f p.2‖^2) := by fun_prop
  let N := μ.prod ν
  have add (p : A×B) : (∫ q, ‖f p-f q‖^2 ∂N)≤
      2*((∫ q, g p q ∂N)+(∫ q, k p q ∂N)) := by
    have gI : Integrable (g p) N := compact_int N (hg.comp ((continuous_const (y:=p)).prodMk continuous_id))
    have kI : Integrable (k p) N := compact_int N (hk.comp ((continuous_const (y:=p)).prodMk continuous_id))
    rw [←integral_add gI kI,←integral_const_mul]
    exact integral_mono (compact_int N (h0.comp (continuous_const.prodMk continuous_id))) ((gI.add kI).const_mul _)
      (fun q => pair_square (y:=f (q.1,p.2)))
  have A1 : (∫ p, ∫ q, g p q ∂N ∂N)=∫ b, oscillation μ (fun a => f (a,b)) ∂ν := by
    rw [average_coordinates μ ν _ (continuous_mean N hg)]
    have collapse (a : A) (b : B) : (∫ q, g (a,b) q ∂N)=∫ c, ‖f (a,b)-f (c,b)‖^2 ∂μ := by
      rw [average_coordinates μ ν (g (a,b)) (hg.comp (continuous_const.prodMk continuous_id))]
      simp [g]
    simp_rw [collapse]
    apply swap_coordinates
    apply continuous_mean μ
    change Continuous (fun p : (A×B)×A => ‖f (p.1.1,p.1.2)-f (p.2,p.1.2)‖^2)
    fun_prop
  have A2 : (∫ p, ∫ q, k p q ∂N ∂N)=∫ a, oscillation ν (fun b => f (a,b)) ∂μ := by
    rw [swap_coordinates N N k hk]
    have hk' : Continuous (uncurry fun q p => k p q) := hk.comp continuous_swap
    rw [average_coordinates μ ν _ (continuous_mean N hk')]
    have collapse (c : A) (d : B) : (∫ p, k p (c,d) ∂N)=∫ b, ‖f (c,b)-f (c,d)‖^2 ∂ν := by
      rw [average_coordinates μ ν (fun p => k p (c,d)) (hk'.comp (continuous_const.prodMk continuous_id))]
      simp [k]
    simp_rw [collapse]
    simp only [oscillation]
    apply integral_congr_ae
    filter_upwards with c
    apply swap_coordinates
    change Continuous (fun p : B×B => ‖f (c,p.2)-f (c,p.1)‖^2)
    fun_prop
  rw [←A1,←A2,←integral_add (compact_int N (continuous_mean N hg)) (compact_int N (continuous_mean N hk)),
    ←integral_const_mul]
  exact integral_mono (compact_int N (continuous_mean N h0))
    (compact_int N (continuous_const.mul ((continuous_mean N hg).add (continuous_mean N hk)))) add

end Product

/-- An estimate measured with the operator norm of the full real derivative. -/
def BoxEstimate {A V : Type*} [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure A) (chart : A → V) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : ℝ) : Prop :=
  ∀ f : V → E, ContDiff ℝ 1 f →
    oscillation μ (f ∘ chart)≤K*(∫ a, ‖fderiv ℝ f (chart a)‖^2 ∂μ)

theorem unit_estimate : BoxEstimate volume ((↑) : I → ℝ) E 1 := by
  intro f hf
  simpa [norm_deriv_eq_norm_fderiv] using! interval_oscillation f hf

omit [CompleteSpace E] in
theorem product_estimate {A B V W : Type*} [MetricSpace A] [MetricSpace B] [CompactSpace A]
    [CompactSpace B] [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a : A → V} {b : B → W} (ha : Continuous a) (hb : Continuous b) {K L : ℝ}
    (hK : 0≤K) (hL : 0≤L) (u : BoxEstimate μ a E K) (v : BoxEstimate ν b E L) :
    BoxEstimate (μ.prod ν) (fun p : A×B => (a p.1,b p.2)) E (2*(K+L)) := by
  intro f hf
  let g (p : A×B) := f (a p.1,b p.2)
  let D (p : A×B) := ‖fderiv ℝ f (a p.1,b p.2)‖^2
  have cg : Continuous g := hf.continuous.comp ((ha.comp continuous_fst).prodMk (hb.comp continuous_snd))
  have cD : Continuous D := ((hf.continuous_fderiv one_ne_zero).comp
    ((ha.comp continuous_fst).prodMk (hb.comp continuous_snd))).norm.pow 2
  have df := hf.differentiable one_ne_zero
  let L₁ := ContinuousLinearMap.inl ℝ V W
  let L₂ := ContinuousLinearMap.inr ℝ V W
  have n₁ : ‖L₁‖≤1 := L₁.opNorm_le_bound zero_le_one (fun x => by simp [L₁,Prod.norm_def])
  have n₂ : ‖L₂‖≤1 := L₂.opNorm_le_bound zero_le_one (fun x => by simp [L₂,Prod.norm_def])
  have rA (y : B) : oscillation μ (fun x => g (x,y))≤K*(∫ x, D (x,y) ∂μ) := by
    let j (x : V) := (x,b y)
    have hj : ContDiff ℝ 1 j := contDiff_id.prodMk contDiff_const
    refine (u (f ∘ j) (hf.comp hj)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    apply integral_mono (compact_int _ ((((hf.comp hj).continuous_fderiv one_ne_zero).comp ha).norm.pow 2))
      (compact_int _ (cD.comp (continuous_id.prodMk continuous_const)))
    intro x
    have e : fderiv ℝ j (a x)=L₁ :=
      ((hasFDerivAt_id (a x)).prodMk (hasFDerivAt_const (b y) (a x))).fderiv
    change ‖fderiv ℝ (f ∘ j) (a x)‖^2≤‖fderiv ℝ f (j (a x))‖^2
    rw [fderiv_comp _ (df _) (hj.differentiable one_ne_zero _),e]
    exact pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ f _).opNorm_comp_le L₁).trans
      ((mul_le_mul_of_nonneg_left n₁ (norm_nonneg _)).trans_eq (mul_one _))) 2
  have rB (x : A) : oscillation ν (fun y => g (x,y))≤L*(∫ y, D (x,y) ∂ν) := by
    let j (y : W) := (a x,y)
    have hj : ContDiff ℝ 1 j := contDiff_const.prodMk contDiff_id
    refine (v (f ∘ j) (hf.comp hj)).trans (mul_le_mul_of_nonneg_left ?_ hL)
    apply integral_mono (compact_int _ ((((hf.comp hj).continuous_fderiv one_ne_zero).comp hb).norm.pow 2))
      (compact_int _ (cD.comp (continuous_const.prodMk continuous_id)))
    intro y
    have e : fderiv ℝ j (b y)=L₂ :=
      ((hasFDerivAt_const (a x) (b y)).prodMk (hasFDerivAt_id (b y))).fderiv
    change ‖fderiv ℝ (f ∘ j) (b y)‖^2≤‖fderiv ℝ f (j (b y))‖^2
    rw [fderiv_comp _ (df _) (hj.differentiable one_ne_zero _),e]
    exact pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ f _).opNorm_comp_le L₂).trans
      ((mul_le_mul_of_nonneg_left n₂ (norm_nonneg _)).trans_eq (mul_one _))) 2
  have cA : Continuous (fun y => oscillation μ (fun x => g (x,y))) := by
    apply continuous_mean μ
    apply continuous_mean μ
    change Continuous (fun p : (B×A)×A => ‖g (p.1.2,p.1.1)-g (p.2,p.1.1)‖^2)
    fun_prop
  have cB : Continuous (fun x => oscillation ν (fun y => g (x,y))) := by
    apply continuous_mean ν
    apply continuous_mean ν
    change Continuous (fun p : (A×B)×B => ‖g (p.1.1,p.1.2)-g (p.1.1,p.2)‖^2)
    fun_prop
  have dA : Continuous (fun y => ∫ x, D (x,y) ∂μ) := continuous_mean μ (g:=fun y x => D (x,y)) (cD.comp continuous_swap)
  have dB : Continuous (fun x => ∫ y, D (x,y) ∂ν) := continuous_mean ν (g:=fun x y => D (x,y)) cD
  have uA := integral_mono (compact_int ν cA)
    (compact_int ν ((continuous_const (y:=K )).fun_mul dA)) rA
  have uB := integral_mono (compact_int μ cB)
    (compact_int μ ((continuous_const (y:=L )).fun_mul dB)) rB
  rw [integral_const_mul,←swap_coordinates μ ν (fun x y => D (x,y)) cD,←average_coordinates μ ν D cD] at uA
  rw [integral_const_mul,←average_coordinates μ ν D cD] at uB
  have both := product_oscillation μ ν g cg
  change oscillation (μ.prod ν) g≤2*(K+L)*(∫ p, D p ∂μ.prod ν)
  linarith

def squareCoordinates (p : I×I) : ℝ×ℝ := (p.1,p.2)
def fourCoordinates (p : (I×I)×(I×I)) := (squareCoordinates p.1,squareCoordinates p.2)

theorem square_estimate : BoxEstimate volume squareCoordinates E 4 := by
  convert product_estimate continuous_subtype_val continuous_subtype_val
    (zero_le_one' ℝ) (zero_le_one' ℝ) (unit_estimate (E:=E)) (unit_estimate (E:=E)) using 1 <;> first | rfl | norm_num

theorem four_estimate : BoxEstimate volume fourCoordinates E 16 := by
  have c : Continuous squareCoordinates := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  convert product_estimate c c (by norm_num : (0:ℝ)≤4) (by norm_num : (0:ℝ)≤4)
    (square_estimate (E:=E)) (square_estimate (E:=E)) using 1 <;> first | rfl | norm_num

end Ricci5.ScalarBox
