import Ricci5.KummerA5Lag

/-! # Absolute summability in physical time for locally weighted L¹ data -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {p : Params} {c ε M : ℝ} {f : Fn} {u : Point} {n : ℕ}

theorem Input₁.absolute (a : Input₁ p c ε f M) : Input₁ p c ε (fun x => |f x|) M := by
  have e : lifted p (fun x => |f x|) = fun y => |lifted p f y| := by
    funext y; by_cases h : y ∈ slab p.length
    · rw [lifted_eq _ h,lifted_eq _ h,abs_div,abs_of_pos p.speed]
    rw [lifted_off _ h,lifted_off _ h,abs_zero]
  refine ⟨?_,a.radius,a.nn,?_,fun v hv x h => by simpa using! a.bound hv x h⟩
  · rw [e]
    refine ⟨by simpa only [Real.norm_eq_abs] using! a.temp.meas.norm,?_⟩
    have e' : damp (fun y => |lifted p f y|) = damp (lifted p f) := by ext; simp [damp]
    rw [e']; exact a.temp.int
  rw [e]; simpa only [total₁,damp,abs_abs] using! a.mass

theorem profile_major (p : Params) (f : Fn) (u : Point) (b h : ℝ) :
    ‖profile p f u b h‖ ≤ profile p (fun x => |f x|) u b h := by
  have e (x : ℝ) : |bell x * history p f u h x| =
      bell x * history p (fun t => |f t|) u h x := by
    rw [abs_mul,abs_of_pos (show 0 < bell x from Real.exp_pos _)]
    unfold history
    by_cases w : (u.1-h, u.2-Real.sqrt (p.a*h)*x) ∈ p.strip
    · simp [w]
    simp [w]
  rw [Real.norm_eq_abs,profile,profile,abs_mul,abs_of_nonneg (share_nn _ _ _),
    marginalHeat,marginalHeat,abs_div,abs_of_pos Z_pos]
  apply mul_le_mul_of_nonneg_left _ (share_nn _ _ _)
  apply div_le_div_of_nonneg_right _ Z_pos.le
  simp_rw [←e]; exact abs_integral_le_integral_abs

theorem Input₁.lag_sum (a : Input₁ p c ε f M) (l : level p n ≤ ε)
    (h : Box p c (level p n) u) :
    Summable (fun i => ∫ t, ‖profile p f u (level p i) t‖) := by
  apply Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
    _ (a.absolute.flow_sum l (j:=0) (by decide) h)
  intro i
  have d := level_pos p i
  have z := a.absolute.temp.profile_int d u
  exact (integral_mono (a.temp.profile_int d u).1.norm z.1
    (profile_major _ _ _ _)).trans_eq z.2

theorem integrable_series {ι Ω : Type} [Countable ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ι → Ω → ℝ} (a : ∀ n, Integrable (F n) μ) (s : Summable fun n => ∫ x, ‖F n x‖ ∂μ) :
    Integrable (fun x => ∑' n, F n x) μ := by
  refine ⟨AEStronglyMeasurable.tsum (fun i => (a i).1),?_⟩
  apply lt_of_le_of_lt (lintegral_mono (fun x => enorm_tsum_le_tsum_enorm (f:=fun n => F n x)))
  rw [lintegral_tsum (fun i => (a i).1.enorm)]
  have e (n : ι) : (∫⁻ x, ‖F n x‖ₑ ∂μ) = ‖∫ x, ‖F n x‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (a n).norm,ENNReal.coe_nnreal_eq,coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg (fun x => abs_nonneg (F n x)))]
    simp only [coe_nnnorm,Real.norm_eq_abs]
  rw [funext e]
  exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.2
    (NNReal.summable_coe.1 s.abs))

theorem Input₁.marginal (a : Input₁ p c ε f M) (l : level p n ≤ ε)
    (h : Box p c (level p n) u) :
    IntegrableOn (marginalHeat p f u) (Ioc 0 (u.1-p.t₀)) ∧
      flow p f 0 u = ∫ t in Ioc 0 (u.1-p.t₀), marginalHeat p f u t := by
  have m (i) := (a.temp.profile_int (level_pos p i) u).1
  have e := funext (fun t => (profile_sum f h.mem t).tsum_eq)
  constructor
  · rw [←integrable_indicator_iff measurableSet_Ioc,←e]
    exact integrable_series m (a.lag_sum l h)
  have d := integral_tsum_of_summable_integral_norm m (a.lag_sum l h)
  rw [e,integral_indicator measurableSet_Ioc] at d
  simp_rw [(a.temp.profile_int (level_pos _ _) u).2] at d
  exact d

end Ricci5.Kummer.Terminal
