import Ricci5.EguchiHansonCapCommutator
import Ricci5.EguchiHansonLimitRigidity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Mollification of a C¹ covector in affine coordinates. The constant
coefficient row vanishes exactly. The variable coefficient row is a finite
sum of commutators with the entries of the inverse Hermitian metric. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace Ricci5.Kummer.CapSmoothing
open CanonicalForm Wirtinger HodgeOverlap

private theorem avg_add {g h : C2 → ℂ} (hg : Continuous g) (hh : Continuous h) (r : ℝ) (x : C2) :
    average kernel (fun z => g z+h z) r x = average kernel g r x+average kernel h r x := by
  have hz : Continuous (fun y : C2 => x-r • y) := by fun_prop
  simp only [average,smul_add]
  exact integral_add (integrable_weight kernel_smooth.continuous kernel_compact (hg.comp hz))
    (integrable_weight kernel_smooth.continuous kernel_compact (hh.comp hz))

private theorem avg_mul (c : ℂ) (g : C2 → ℂ) (r : ℝ) (x : C2) :
    average kernel (fun z => c*g z) r x = c*average kernel g r x := by
  simp only [average, ←mul_smul_comm, integral_const_mul]

private theorem avg_sub {g h : C2 → ℂ} (hg : Continuous g) (hh : Continuous h) (r : ℝ) (x : C2) :
    average kernel (fun z => g z-h z) r x = average kernel g r x-average kernel h r x := by
  have hz : Continuous (fun y : C2 => x-r • y) := by fun_prop
  simp only [average,smul_sub]
  exact integral_sub (integrable_weight kernel_smooth.continuous kernel_compact (hg.comp hz))
    (integrable_weight kernel_smooth.continuous kernel_compact (hh.comp hz))

def coeff (w : C2 → C2) (j : Fin 2) (p : C2) : ℂ := component (w p) j

theorem coeff_C1 {w : C2 → C2} (hw : ContDiff ℝ 1 w) (j : Fin 2) : ContDiff ℝ 1 (coeff w j) := by
  fin_cases j
  · exact contDiff_fst.comp hw
  · exact contDiff_snd.comp hw

def jet (w : C2 → C2) (b : Bool) (i j : Fin 2) (p : C2) :=
  ChartCompactness.wirtingerJet b i j (fderiv ℝ w p)

private theorem directional_coeff {w : C2 → C2} (hw : ContDiff ℝ 1 w) (j : Fin 2) (p v : C2) :
    fderiv ℝ (coeff w j) p v = component (fderiv ℝ w p v) j := by
  have hd := (hw.differentiable (by norm_num) p).hasFDerivAt
  fin_cases j
  · exact congrArg (fun A : C2 →L[ℝ] ℂ => A v) hd.fst.fderiv
  · exact congrArg (fun A : C2 →L[ℝ] ℂ => A v) hd.snd.fderiv

private theorem jet_eq {w : C2 → C2} (hw : ContDiff ℝ 1 w) (b : Bool) (i j : Fin 2) :
    jet w b i j = fun p => (1/2 : ℂ) * (fderiv ℝ (coeff w j) p (axis i) +
      sign b*fderiv ℝ (coeff w j) p (Complex.I • axis i)) := by
  funext p
  rw [directional_coeff hw, directional_coeff hw]
  rfl

theorem jet_continuous {w : C2 → C2} (hw : ContDiff ℝ 1 w) (b : Bool) (i j : Fin 2) :
    Continuous (jet w b i j) := by
  have H (v : C2) : Continuous (fun p => fderiv ℝ (coeff w j) p v) :=
    ((coeff_C1 hw j).continuous_fderiv (by norm_num)).clm_apply continuous_const
  rw [jet_eq hw]
  exact
    (continuous_const (y := (1/2 : ℂ))).mul ((H (axis i)).add
      ((continuous_const (y:=sign b)).mul (H (Complex.I • axis i))))

def smoothForm (w : C2 → C2) (hw : ContDiff ℝ 1 w) (r : ℝ) (hr : r ≠ 0) : Vec := fun j =>
  pack (average kernel (coeff w j) r)
    (average_smooth kernel_smooth kernel_compact (coeff_C1 hw j).continuous hr)

theorem W_smoothForm {w : C2 → C2} (hw : ContDiff ℝ 1 w) {r : ℝ} (hr : r≠0)
    (b : Bool) (i j : Fin 2) (x : C2) :
    (W b (axis i) (smoothForm w hw r hr j)).val x = average kernel (jet w b i j) r x := by
  have H (v : C2) : Continuous (fun p => fderiv ℝ (coeff w j) p v) :=
    ((coeff_C1 hw j).continuous_fderiv (by norm_num)).clm_apply continuous_const
  change (1/2:ℂ)*(fderiv ℝ (average kernel (coeff w j) r) x (axis i) +
    sign b*fderiv ℝ (average kernel (coeff w j) r) x (Complex.I • axis i)) = _
  have sin : Continuous (fun p => sign b*fderiv ℝ (coeff w j) p (Complex.I • axis i)) := by fun_prop (disch := assumption)
  rw [jet_eq hw, avg_mul, avg_add (H (axis i)) sin, avg_mul,
    fderiv_average_input (coeff_C1 hw j) hr, fderiv_average_input (coeff_C1 hw j) hr]

theorem curl_smooth_zero {a : ℝ} {ha : 0<a} {w : C2 → C2} (hw : ContDiff ℝ 1 w)
    (hz : ∀ p, residual a ha w p=0) {r : ℝ} (hr : r≠0) :
    curl (smoothForm w hw r hr)=0 := by
  have row : (fun p => jet w false 0 1 p-jet w false 1 0 p) = fun _ => 0 :=
    funext (fun p => congrArg Prod.fst (hz p))
  apply Wirtinger.ext
  intro x
  simp only [atPoint_apply,curl,sub_apply,zero_apply,W_smoothForm hw hr]
  rw [←avg_sub (jet_continuous hw _ _ _) (jet_continuous hw _ _ _), row]
  simp [average]

theorem gauge_smooth_commutators {a : ℝ} (ha : 0<a) {w : C2 → C2} (hw : ContDiff ℝ 1 w)
    (hz : ∀ p, residual a ha w p=0) {r : ℝ} (hr : r≠0) :
    (Wirtinger.gauge (EHMaximum.inverse a ha) (smoothForm w hw r hr)).val =
      fun x => ∑ b, ∑ i, commutator (EHMaximum.inverse a ha i b).val (jet w true b i) r x := by
  let h := EHMaximum.inverse a ha
  have row : (fun p => ∑ b, ∑ i, (h i b).val p*jet w true b i p) = fun _ => 0 :=
    funext (fun p => congrArg Prod.snd (hz p))
  have terms (i b : Fin 2) := (smooth (h i b)).continuous.mul (jet_continuous hw true b i)
  funext x
  have avgrow : average kernel (fun p => ∑ b, ∑ i, (h i b).val p*jet w true b i p) r x = 0 := by
    rw [row]; simp [average]
  let T (i b : Fin 2) := fun p => (h i b).val p*jet w true b i p
  have tc (i b : Fin 2) : Continuous (T i b) := terms i b
  have sc (b : Fin 2) : Continuous (fun p => T 0 b p+T 1 b p) := (tc 0 b).add (tc 1 b)
  simp only [Fin.sum_univ_two] at avgrow
  rw [avg_add (sc 0) (sc 1),avg_add (tc 0 0) (tc 1 0),avg_add (tc 0 1) (tc 1 1)] at avgrow
  dsimp only [T,h] at avgrow
  change (Wirtinger.gauge h _).val x=_
  simp only [Wirtinger.gauge, Fin.sum_univ_two, add_apply, mul_apply, W_smoothForm hw hr, commutator]
  dsimp only [h]
  linear_combination avgrow

theorem gauge_deriv_tendsto {a : ℝ} (ha : 0<a) {w : C2 → C2} (hw : ContDiff ℝ 1 w)
    (hz : ∀ p, residual a ha w p=0) {r : ℕ → ℝ} (hn : ∀ n,r n≠0) (hr : Tendsto r atTop (𝓝 0))
    {x : ℕ → C2} {p : C2} (hx : Tendsto x atTop (𝓝 p)) (v : C2) :
    Tendsto (fun n => fderiv ℝ (Wirtinger.gauge (EHMaximum.inverse a ha) (smoothForm w hw (r n) (hn n))).val
      (x n) v) atTop (𝓝 0) := by
  let h := EHMaximum.inverse a ha
  let g (b i : Fin 2) := jet w true b i
  have hd (b i : Fin 2) (n : ℕ) : DifferentiableAt ℝ (commutator (h i b).val (g b i) (r n)) (x n) := by
    have H {k : C2 → ℂ} (hk : Continuous k) :=
      (average_smooth kernel_smooth kernel_compact hk (hn n)).differentiable (by norm_num) (x n)
    exact ((diff (h i b) _).mul (H (jet_continuous hw _ _ _))).sub
      (H ((smooth _).continuous.mul (jet_continuous hw _ _ _)))
  have H (b i : Fin 2) := tendsto_fderiv_commutator ((smooth (h i b)).of_le (by norm_num))
    (jet_continuous hw true b i) hn hr hx v
  have eq (n : ℕ) : fderiv ℝ (Wirtinger.gauge h (smoothForm w hw (r n) (hn n))).val (x n) v =
      ∑ b, ∑ i, fderiv ℝ (commutator (h i b).val (g b i) (r n)) (x n) v := by
    rw [gauge_smooth_commutators ha hw hz]
    change fderiv ℝ (fun z => ∑ b, ∑ i, commutator (h i b).val (g b i) (r n) z) (x n) v=_
    have M (b : Fin 2) := (hd b 0 n).hasFDerivAt.add (hd b 1 n).hasFDerivAt
    simpa only [Fin.sum_univ_two, ContinuousLinearMap.add_apply,Pi.add_def] using
      congrArg (fun A : C2 →L[ℝ] ℂ => A v) ((M 0).add (M 1)).fderiv
  change Tendsto (fun n => fderiv ℝ (Wirtinger.gauge h (smoothForm w hw (r n) (hn n))).val (x n) v) _ _
  simp_rw [eq]
  simpa only [Fin.sum_univ_two, g, add_zero] using
    ((H 0 0).add (H 0 1)).add ((H 1 0).add (H 1 1))

end Ricci5.Kummer.CapSmoothing
