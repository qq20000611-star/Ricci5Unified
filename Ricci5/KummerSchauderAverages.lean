import Ricci5.KummerSchauderKernel

/-! Differentiation, cancellation and integration by parts for compact
averages at an arbitrary centre and radius in the actual four real coordinates. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric Function
namespace Ricci5.Kummer.Schauder

def avg (k : Kernel) (f : E → ℝ) (x : E) (t : ℝ) := ∫ y : E, k y*f (x+t • y)
def size (k : Kernel) := ∫ y : E, |k y|

theorem size_nonneg (k : Kernel) : 0≤size k := integral_nonneg fun _ => abs_nonneg _

theorem weighted_integrable (k : Kernel) {g : E → ℝ} (hc : Continuous g) :
    Integrable (fun y => k y*g y) := (k.smooth.continuous.mul hc).integrable_of_hasCompactSupport
      (k.compact.mul_right (f':=g))

theorem avg_integrable (k : Kernel) (f : Field) (x : E) (t : ℝ) :
    Integrable (fun y => k y*f (x+t • y)) :=
  weighted_integrable k (f.smooth.continuous.comp (show Continuous (fun y : E => x+t • y) by fun_prop))

theorem avg_zero (f : E → ℝ) (x : E) : avg eta f x 0=massEta*f x := by
  simp [avg,massEta,integral_mul_const]

theorem avg_bound (k : Kernel) {g : E → ℝ} {x : E} {t B : ℝ}
    (hc : Continuous g) (h : ∀ y : E, ‖y‖≤2 → |g (x+t • y)|≤B) :
    |avg k g x t|≤size k*B := by
  have hi : Integrable (fun y : E => |k y|) := k.smooth.continuous.abs.integrable_of_hasCompactSupport k.compact.abs
  calc
    _ ≤ ∫ y : E, |k y*g (x+t • y)| := by
      simpa only [avg,Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=(volume : Measure E)) (fun y : E => k y*g (x+t • y))
    _ ≤ ∫ y : E, |k y| *B := by
      apply integral_mono ((weighted_integrable k (show Continuous (fun y : E => g (x+t • y)) by fun_prop)).abs) (hi.mul_const B)
      intro y
      change |k y*g (x+t • y)|≤|k y| *B
      rw [abs_mul]
      by_cases hy : ‖y‖≤2
      · exact mul_le_mul_of_nonneg_left (h y hy) (abs_nonneg _)
      · simp [k.outside y (lt_of_not_ge hy)]
    _ = _ := integral_mul_const B _

theorem scaled_derivative_of_diff {f : E → ℝ} (hf : Differentiable ℝ f) (x : E) (t : ℝ) (i : I) (y : E) :
    LocalMetric.partialDeriv (fun v => f (x+t • v)) i y=t*LocalMetric.partialDeriv f i (x+t • y) := by
  have h := (hf _).hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul t |>.const_add x)
  change fderiv ℝ (f ∘ (fun v => x+(t • (id : E → E)) v)) y (Pi.single i 1)=_
  rw [h.fderiv]
  simp [LocalMetric.partialDeriv]

theorem scaled_derivative (f : Field) (x : E) (t : ℝ) (i : I) (y : E) :
    LocalMetric.partialDeriv (fun v => f (x+t • v)) i y=t*f.d i (x+t • y) :=
  scaled_derivative_of_diff f.diff x t i y

theorem avg_integrable_of_continuous (k : Kernel) {g : E → ℝ} (hc : Continuous g) (x : E) (t : ℝ) :
    Integrable (fun y => k y*g (x+t • y)) := weighted_integrable k (show Continuous (fun y : E => g (x+t • y)) by fun_prop)

theorem ibp_c1 (k : Kernel) {f : E → ℝ} (hc : ContDiff ℝ 1 f) (x : E) (t : ℝ) (i : I) :
    t*avg k (LocalMetric.partialDeriv f i) x t= -avg (k.d i) f x t := by
  let g (y : E) := f (x+t • y)
  have hf := hc.differentiable (by norm_num)
  have hp : Continuous (LocalMetric.partialDeriv f i) := (hc.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hg : Differentiable ℝ g := fun y => (hf _).comp y (((hasFDerivAt_id y).const_smul t |>.const_add x).differentiableAt)
  have hd (y : E) : fderiv ℝ g y (Pi.single i 1)=t*LocalMetric.partialDeriv f i (x+t • y) :=
    scaled_derivative_of_diff hf x t i y
  have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=(volume : Measure E))
    (f:=k.val) (g:=g) (v:=Pi.single i 1) (avg_integrable_of_continuous (k.d i) hc.continuous x t)
    (by simpa only [hd,mul_left_comm] using (avg_integrable_of_continuous k hp x t).const_mul t)
    (avg_integrable_of_continuous k hc.continuous x t) (fun x _ => k.toField.diff x) (fun x _ => hg x)
  change t*(∫ y, k y*LocalMetric.partialDeriv f i (x+t • y))= -(∫ y, fderiv ℝ k.val y (Pi.single i 1)*g y)
  simpa only [hd,mul_left_comm (k _) t,integral_const_mul] using H

theorem ibp (k : Kernel) (f : Field) (x : E) (t : ℝ) (i : I) :
    t*avg k (f.d i) x t= -avg (k.d i) f x t :=
  ibp_c1 k (f.smooth.of_le (by norm_num)) x t i

theorem avg_jet (k : Kernel) (f : Field) (x : E) {t : ℝ} (ht : t≠0) (l : List I) :
    avg k (f.jet l) x t=(-1/t)^l.length*avg (k.jet l.reverse) f x t := by
  induction l generalizing k with
  | nil => simp [Field.jet,Kernel.jet]
  | cons i l ih =>
    have h := ibp k (f.jet l) x t i
    have he : avg k ((f.jet l).d i) x t=(-1/t)*avg (k.d i) (f.jet l) x t := by
      field_simp [ht]; linear_combination h
    rw [Field.jet,he,ih,List.reverse_cons,Kernel.jet_append]
    change _=(-1/t)^(l.length+1)*avg ((k.d i).jet l.reverse) f x t
    ring

theorem d_integral_zero (k : Kernel) (i : I) : (∫ y : E, k.d i y)=0 := by
  let one : Field := ⟨fun _ => 1,contDiff_const⟩
  have h := ibp k one 0 0 i
  simpa [avg,one] using h

theorem jet_integral_zero (k : Kernel) {l : List I} (hl : l≠[]) : (∫ y : E, k.jet l y)=0 := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons i l => exact d_integral_zero _ _

theorem avg_cancel (k : Kernel) (hz : (∫ y : E, k y)=0) (f : Field) (x : E) (t : ℝ) :
    avg k f x t=avg k (fun z => f z-f x) x t := by
  simp only [avg,mul_sub,integral_sub (avg_integrable k f x t)
    (weighted_integrable k (continuous_const (y:=f x))),integral_mul_const,hz,zero_mul,sub_zero]

/-- Differentiate the sampling points P(y)+tV(y), with compact support
in the integration variable and a uniform integrable local majorant. -/
theorem moving_mean_c1 (k : Kernel) {f : E → ℝ} (hc : ContDiff ℝ 1 f) {P V : E → E} (hP : Continuous P) (hV : Continuous V) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ y, k y*f (P y+t • V y))
      (∫ y, k y*(fderiv ℝ f (P y+s • V y) (V y))) s := by
  let L (z : ℝ × E) := fderiv ℝ f (P z.2+z.1 • V z.2) (V z.2)
  have hL : Continuous L := ((hc.continuous_fderiv (by norm_num)).comp
    ((hP.comp continuous_snd).add (continuous_fst.smul (hV.comp continuous_snd)))).clm_apply (hV.comp continuous_snd)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall s 1).prod (isCompact_closedBall (0:E) 2)).bddAbove_image hL.abs.continuousOn
  have hB : Integrable (fun y : E => |k y|) := k.smooth.continuous.abs.integrable_of_hasCompactSupport k.compact.abs
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=(volume : Measure E)) (bound:=fun y => |k y| *M)
    (F:=fun t y => k y*f (P y+t • V y)) (F':=fun t y => k y*L (t,y)) (s:=ball s 1) (ball_mem_nhds _ zero_lt_one)
    (Eventually.of_forall fun t => (show Continuous (fun y => k y*f (P y+t • V y)) from k.smooth.continuous.mul (hc.continuous.comp (show Continuous (fun y => P y+t • V y) by fun_prop))).aestronglyMeasurable)
    (weighted_integrable k (show Continuous (fun y => f (P y+s • V y)) from hc.continuous.comp (show Continuous (fun y => P y+s • V y) by fun_prop)))
    (k.smooth.continuous.mul (hL.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun y t ht => ?_) (hB.mul_const M) (ae_of_all _ fun y t _ => ?_)).2
  · rw [Real.norm_eq_abs,abs_mul]
    by_cases hy : ‖y‖≤2
    · exact mul_le_mul_of_nonneg_left (hM (mem_image_of_mem _ ⟨ball_subset_closedBall ht,mem_closedBall_zero_iff.mpr hy⟩)) (abs_nonneg _)
    · simp [k.outside y (lt_of_not_ge hy)]
  · simpa only [L,Function.comp_def,Pi.mul_def,id_eq,one_smul] using
      ((hc.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id t).smul_const (V y)).const_add (P y))).const_mul (k y)

theorem moving_mean (k : Kernel) (f : Field) {P V : E → E} (hP : Continuous P) (hV : Continuous V) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ y, k y*f (P y+t • V y))
      (∫ y, k y*(fderiv ℝ f (P y+s • V y) (V y))) s :=
  moving_mean_c1 k (f.smooth.of_le (by norm_num)) hP hV s

end Ricci5.Kummer.Schauder
