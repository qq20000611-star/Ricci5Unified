import Ricci5.KummerOrbitFrozenRows

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instResponseSplitTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem ModeSite.axis_balance (b : ModeSite) {M : IndependentMarking} (act : b.active M)
    (A : Mat) {x : C2} (hx : x ∈ modeBall) (j : Fin 3) :
    balanceRow j (M.approximateTriple A b.i b.o b.r b.t x) 0 =
      Complex.normSq b.i.areaCoefficient • M.axisGram A (b.point x) j := by
  let p : b.i.domain := ⟨_,b.inside x hx⟩
  let F := b.i.atParam p
  have ac : b.i.param p ∈ b.i.active M.atlas.S := by
    rw [←b.i.chart_symm_param p];exact (act hx).2
  funext k
  have g := (div_eq_iff (area_nonzero b.i)).mp (M.axis_frame_gram A F ac j k)
  rw [show b.point x = b.i.param p from b.i.chart_symm_param p]
  simp only [balanceRow,map_zero,_root_.zero_apply,zero_add,add_zero,Pi.smul_apply,smul_eq_mul]
  change (2:ℝ)⁻¹ * formPfCross (liftTwo b.r b.t (M.axisField A F.index F.parameter.val j))
      (liftTwo b.r b.t (M.axisField A F.index F.parameter.val k)) = _
  change formPfCross (M.axisField A F.index F.parameter.val j)
    (M.axisField A F.index F.parameter.val k) = _ at g
  rw [cross_liftTwo b.hr b.ht,g]
  ring

variable {M : Labels → IndependentMarking} {A : Labels → Mat}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple}
  {u : Labels} {x : C2}

def gramRate (M : Labels → IndependentMarking) (A : Labels → Mat)
    (p u : Labels) (y : Resolved) (j : Fin 3) : Period :=
  fderiv ℝ (fun w => (M w).axisGram (A w) y j) u p

def ModeSite.backgroundRate (b : ModeSite) (M : Labels → IndependentMarking)
    (A : Labels → Mat) (p u : Labels) (x : C2) :=
  fderiv ℝ (b.background M A) (u,x) (p,0)

theorem ModeSite.response_split (b : ModeSite) (act : ∀ᶠ w in 𝓝 u, b.active (M w))
    (hx : x ∈ modeBall) (sm : DifferentiableAt ℝ (b.background M A) (u,x))
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (p : Labels) (j : Fin 3) :
    responseRhs M A T p u b x j =
      -(crossRow j (solutionField T u b x) (b.backgroundRate M A p u x) +
        Complex.normSq b.i.areaCoefficient • gramRate M A p u (b.point x) j) := by
  let W := fun w => b.background M A (w,x)
  let F := fun w => (M w).axisGram (A w) (b.point x) j
  let c := Complex.normSq b.i.areaCoefficient
  have cp : 0 < c := lt_of_lt_of_le (by norm_num) b.area_bounds.1
  let := invertibleOfNonzero cp.ne'
  have e : (fun w => balanceRow j (W w) 0) =ᶠ[𝓝 u] c • F := by
    filter_upwards [act] with w hw
    exact b.axis_balance hw (A w) hx j
  have dw := sm.hasFDerivAt.comp u ((hasFDerivAt_id (𝕜:=ℝ) u).prodMk (hasFDerivAt_const x u))
  have z := DFunLike.congr_fun (e.fderiv_eq (𝕜:=ℝ)) p
  rw [balanceRow_fderiv (show DifferentiableAt ℝ W u from dw.differentiableAt)
    (differentiableAt_const (0:ChartTriple)),fderiv_const_apply,
    fderiv_const_smul_of_invertible c] at z
  have eq : fderiv ℝ W u p = b.backgroundRate M A p u x := DFunLike.congr_fun dw.fderiv p
  rw [eq] at z
  simp only [balanceVariation,map_zero,_root_.zero_apply,zero_add,add_zero,_root_.smul_apply] at z
  unfold gramRate
  rw [← z]
  rfl


theorem bilinearSize_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (W : E →L[ℝ] E →L[ℝ] F) (X V : E) :
    ‖W X V‖ ≤ bilinearSize W * ‖X‖ * ‖V‖ := W.le_opNorm₂ _ _

def rowOperatorBound := ∑ j, bilinearSize (crossRow j)

theorem crossRow_bound (j : Fin 3) (X V : ChartTriple) :
    ‖crossRow j X V‖ ≤ rowOperatorBound * ‖X‖ * ‖V‖ := by
  have h : bilinearSize (crossRow j) ≤ rowOperatorBound :=
    Finset.single_le_sum (f:=fun i => bilinearSize (crossRow i)) (fun _ _ => bilinearSize_nonneg _) (Finset.mem_univ j)
  exact (bilinearSize_bound _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _))

theorem ModeSite.load_bound (b : ModeSite) (act : ∀ᶠ w in 𝓝 u, b.active (M w))
    (h : AllFrames (correctionOrbit T u)) (hx : x ∈ modeBall)
    (sm : DifferentiableAt ℝ (b.background M A) (u,x)) (p : Labels)
    {G L : ℝ} (lp : 0 ≤ L)
    (bd : ‖solutionField T u b x‖^2 ≤ G * (M u).variationDensity (correctionOrbit T u) (b.point x))
    (vl : ‖b.backgroundRate M A p u x‖ ≤ L) :
    ‖responseLoad M A T p u (b.point x)‖^2 ≤
      2*‖gramRate M A p u (b.point x)‖^2 +
      (32 * rowOperatorBound^2 * G * L^2) * (M u).variationDensity (correctionOrbit T u) (b.point x) := by
  let X := solutionField T u b x
  let V := b.backgroundRate M A p u x
  let c := Complex.normSq b.i.areaCoefficient
  let F := responseLoad M A T p u (b.point x)
  let J := gramRate M A p u (b.point x)
  have cp : 0 < c := lt_of_lt_of_le (by norm_num) b.area_bounds.1
  have qp : 0 ≤ rowOperatorBound := Finset.sum_nonneg (fun _ _ => bilinearSize_nonneg _)
  have e : ‖F‖ ≤ ‖J‖ + 4 * (rowOperatorBound * ‖X‖ * L) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖J‖ + 4 * (rowOperatorBound * ‖X‖ * L))).mpr
    intro j
    have eq : c • F j = -(crossRow j X V + c • J j) :=
      (b.response_load act h hx sm p j).symm.trans (b.response_split act hx sm T p j)
    have z := congrArg norm eq
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos cp] at z
    have l := (norm_add_le (crossRow j X V) (c • J j))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos cp] at l
    have a := (crossRow_bound j X V).trans (mul_le_mul_of_nonneg_left vl
      (mul_nonneg qp (norm_nonneg _)))
    have k := mul_le_mul_of_nonneg_left (norm_le_pi_norm J j) cp.le
    have t : 1/4 ≤ c := b.area_bounds.1
    apply le_of_mul_le_mul_left _ cp
    nlinarith only [l,a,k,z,
      mul_le_mul_of_nonneg_right t (show 0 ≤ rowOperatorBound*‖X‖*L by positivity)]
  have a := pow_le_pow_left₀ (norm_nonneg _) e 2
  have z := mul_le_mul_of_nonneg_left bd (show 0 ≤ 32 * rowOperatorBound^2 * L^2 by positivity)
  change ‖X‖^2 ≤ _ at bd
  change ‖F‖^2 ≤ 2*‖J‖^2 + _
  unfold X at a
  nlinarith only [a,z,sq_nonneg (‖J‖ - 4 * (rowOperatorBound * ‖solutionField T u b x‖ * L))]

end Ricci5.Kummer.Forms.IndependentMarking
