import Ricci5.KummerWeightScaling

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On a punctured flat lift the transition parameter s=r²/S need not
converge. The cutoff support gives estimates uniform over its full range. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.FibreWeight
open CanonicalForm CapMetric HodgeAffine Annular

theorem slope_bound {s b : ℝ} (hs : 0≤s) (hb : 0<b) :
    |densitySlope s b|≤cutoffDerivativeBound/b^2 := by
  by_cases hh : 2<s*b
  · rw [densitySlope,Radial.deriv_cutoff_outer hh,mul_zero,abs_zero]
    exact div_nonneg cutoffDerivativeBound_spec.1 (sq_nonneg _)
  · have hr : s/(2*b)≤1/b^2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_gt hh) hb.le]
    rw [densitySlope,abs_mul,abs_of_nonneg (div_nonneg hs (by positivity))]
    simpa only [one_div,div_eq_inv_mul,mul_one] using
      mul_le_mul hr (cutoffDerivativeBound_spec.2 (s*b)) (abs_nonneg _) (by positivity)

theorem momentum_lower {t b : ℝ} (ht : 0≤t) (hb : 0<b) (s : ℝ) : b≤momentumN t s b := by
  rw [momentumN,Real.le_sqrt hb.le (add_nonneg (sq_nonneg _) (mul_nonneg ht (Radial.cutoff_nonneg _)))]
  linarith [mul_nonneg ht (Radial.cutoff_nonneg (s*b))]

theorem profiles_converge {t s : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (ht' : ∀ n,0≤t n)
    (hs : ∀ n,0≤s n) {b : ℝ} (hb : 0<b) :
    Tendsto (fun n => momentumN (t n) (s n) b) atTop (𝓝 b) ∧
      Tendsto (fun n => densityN (t n) (s n) b) atTop (𝓝 1) := by
  have cut : Tendsto (fun n => t n*Radial.cutoff (s n*b)) atTop (𝓝 0) :=
    squeeze_zero (fun n => mul_nonneg (ht' n) (Radial.cutoff_nonneg _))
      (fun n => mul_le_of_le_one_right (ht' n) (Radial.cutoff_le_one _)) ht
  have sl : Tendsto (fun n => t n*densitySlope (s n) b) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun n => t n*(cutoffDerivativeBound/b^2))
    · exact Eventually.of_forall fun n => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ht' n)]
        exact mul_le_mul_of_nonneg_left (slope_bound (hs n) hb) (ht' n)
    · simpa using ht.mul_const (cutoffDerivativeBound/b^2)
  have arg : Tendsto (fun n => b^2+t n*Radial.cutoff (s n*b)) atTop (𝓝 (b^2)) := by simpa using cut.const_add (b^2)
  constructor
  · convert (Real.continuous_sqrt.tendsto (b^2)).comp arg using 1
    · rfl
    · rw [Real.sqrt_sq hb.le]
  · simpa [densityN] using sl.const_add 1

theorem dual_lagrange (z w : C2) :
    Complex.normSq (covPair w (transverse z))+Complex.normSq (covPair w z)=flatNorm z*flatNorm w := by
  simp [covPair,transverse,flatNorm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  ring

theorem flat_cone_dual {z : C2} (hz : 0<flatNorm z) (w : C2) : coneDual (flatNorm z) 1 z w=flatNorm w := by
  have e : (1/flatNorm z*(flatNorm z)^2)⁻¹=(flatNorm z)⁻¹ := by field_simp [hz.ne']
  unfold coneDual diagonal
  simp only [e,←mul_add,dual_lagrange,←mul_assoc,inv_mul_cancel₀ hz.ne',one_mul]

theorem dual_profile_limit {t s : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (ht' : ∀ n,0≤t n)
    (hs : ∀ n,0≤s n) {z : C2} (hz : 0<flatNorm z) {w : ℕ → C2} {v : C2}
    (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n => normalizedConeDual (t n) (s n) z (w n)) atTop (𝓝 (flatNorm v)) := by
  obtain ⟨hq,hd⟩:=profiles_converge ht ht' hs hz
  have pair (x : C2) : Continuous (fun c : C2 => Complex.normSq (covPair c x)) := by
    unfold covPair; fun_prop
  have rd := (hd.div hq hz.ne').mul_const ((flatNorm z)^2)
  have nz : 1/flatNorm z*(flatNorm z)^2≠0 := by positivity
  rw [←flat_cone_dual hz]
  exact ((hq.inv₀ hz.ne').mul ((pair (transverse z)).continuousAt.tendsto.comp hw)).add
    ((rd.inv₀ nz).mul ((pair z).continuousAt.tendsto.comp hw))

/-- Local two-sided comparison for every normalized shell and all values
of the cutoff parameter. Both constants are chosen before the scale. -/
theorem shell_comparison (δ : ℝ) :
    ∃ τ l u : ℝ, 0<τ ∧ 0<l ∧ 0<u ∧ ∀ t∈Icc (0:ℝ) τ, ∀ s : ℝ, 0≤s → ∀ z : C2,
      1/4≤flatNorm z → flatNorm z≤4 → ∀ w : C2,
      let D:=normalizedConeDual t s z w/(t+(flatNorm z)^2)^(δ/2)
      l*D≤flatNorm w ∧ flatNorm w≤u*D := by
  let M:=cutoffDerivativeBound
  have hm : 0≤M := cutoffDerivativeBound_spec.1
  let τ:=1/(1+32*M)
  have hp : 0<1+32*M := by linarith
  have hτ : 0<τ := one_div_pos.mpr hp
  let K:=Icc (1/16:ℝ) 17
  have ne : K.Nonempty := ⟨1,by constructor <;> norm_num⟩
  have pos (x : ℝ) (hx : x∈K) : 0<x := lt_of_lt_of_le (by norm_num) hx.1
  have cp : ContinuousOn (fun x : ℝ => x^(δ/2)) K :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (pos x hx).ne')
  obtain ⟨p₀,h₀,hmin⟩:= isCompact_Icc.exists_isMinOn ne cp
  obtain ⟨p₁,h₁,hmax⟩:= isCompact_Icc.exists_isMaxOn ne cp
  refine ⟨τ,p₀^(δ/2)/1024,1024*p₁^(δ/2),hτ,div_pos (Real.rpow_pos_of_pos (pos _ h₀) _) (by norm_num),
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (pos _ h₁) _),?_⟩
  intro t ht s hs z hb hb' w
  let b:=flatNorm z
  let Q:=momentumN t s b
  let D:=densityN t s b
  have bpos : 0<b := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) hb
  have bs : 1/16≤b^2 := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/4) hb]
  have bs' : b^2≤16 := by nlinarith only [mul_self_le_mul_self bpos.le hb']
  have tsmall := (le_div_iff₀ hp).mp ht.2
  have tm : 0≤t*M := mul_nonneg ht.1 hm
  have t₁ : t≤1 := by nlinarith only [tsmall,tm]
  have qpos : 0<Q := momentum_posN ht.1 bpos _
  have qlo : 1/4≤Q := hb.trans (momentum_lower ht.1 bpos s)
  have qsq : Q^2=b^2+t*Radial.cutoff (s*b) := Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg ht.1 (Radial.cutoff_nonneg _)))
  have qhi : Q≤5 := by nlinarith [mul_le_of_le_one_right ht.1 (Radial.cutoff_le_one (s*b))]
  have sl : |densitySlope s b|≤16*M := (slope_bound hs bpos).trans <|
    (div_le_iff₀ (sq_pos_of_pos bpos)).mpr (by nlinarith only [mul_le_mul_of_nonneg_right bs hm])
  have s₀:=mul_le_mul_of_nonneg_left (abs_le.mp sl).1 ht.1
  have s₁:=mul_le_mul_of_nonneg_left (abs_le.mp sl).2 ht.1
  have d₀ : 1/2≤D := by change _≤1+t*densitySlope s b; nlinarith only [s₀,tsmall,ht.1]
  have d₁ : D≤2 := by change 1+t*densitySlope s b≤_; nlinarith only [s₁,tsmall,ht.1]
  have dpos : 0<D := by linarith
  have denpos : 0<D*b^2 := mul_pos dpos (sq_pos_of_pos bpos)
  have dlo : 1/32≤D*b^2 := by nlinarith only [mul_le_mul d₀ bs (by norm_num) dpos.le]
  have dhi : D*b^2≤32 := by nlinarith only [mul_le_mul d₁ bs' (sq_nonneg b) (by norm_num)]
  have a₀ : 1/128≤1/Q := (le_div_iff₀ qpos).mpr (by linarith)
  have a₁ : 1/Q≤160 := (div_le_iff₀ qpos).mpr (by linarith)
  have c₀ : 1/128≤Q/(D*b^2) := (le_div_iff₀ denpos).mpr (by linarith)
  have c₁ : Q/(D*b^2)≤160 := (div_le_iff₀ denpos).mpr (by linarith)
  let A:=Complex.normSq (covPair w (transverse z))
  let B:=Complex.normSq (covPair w z)
  have abe : A+B=b*flatNorm w := dual_lagrange _ _
  have A₀ : 0≤A := Complex.normSq_nonneg _
  have B₀ : 0≤B := Complex.normSq_nonneg _
  have W₀ : 0≤flatNorm w := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have e : normalizedConeDual t s z w=1/Q*A+Q/(D*b^2)*B := by
    change Q⁻¹*A+(D/Q*b^2)⁻¹*B=_
    field_simp [qpos.ne',dpos.ne',bpos.ne']
  have small : flatNorm w≤1024*normalizedConeDual t s z w := by
    rw [e]; nlinarith only [mul_le_mul_of_nonneg_right a₀ A₀,mul_le_mul_of_nonneg_right c₀ B₀,
      abe,mul_le_mul_of_nonneg_right hb W₀,W₀]
  have large : normalizedConeDual t s z w≤1024*flatNorm w := by
    rw [e]; nlinarith only [mul_le_mul_of_nonneg_right a₁ A₀,mul_le_mul_of_nonneg_right c₁ B₀,
      abe,mul_le_mul_of_nonneg_right hb' W₀,W₀]
  have en : 0≤normalizedConeDual t s z w := by linarith
  have mem : t+b^2∈K := ⟨by linarith [ht.1],by linarith⟩
  have mn:=(isMinOn_iff.mp hmin) _ mem
  have mx:=(isMaxOn_iff.mp hmax) _ mem
  have wp:=Real.rpow_pos_of_pos (pos _ mem) (δ/2)
  change p₀^(δ/2)/1024*(normalizedConeDual t s z w/(t+b^2)^(δ/2))≤_ ∧ _≤1024*p₁^(δ/2)*_
  constructor
  · rw [←mul_div_assoc]; apply (div_le_iff₀ wp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right mn en,mul_le_mul_of_nonneg_right large wp.le]
  · rw [←mul_div_assoc]; apply (le_div_iff₀ wp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right mx W₀,mul_le_mul_of_nonneg_left small (Real.rpow_pos_of_pos (pos _ h₁) (δ/2)).le]

end Ricci5.Kummer.FibreWeight
