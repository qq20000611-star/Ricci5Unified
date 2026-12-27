import Ricci5.KummerOrbitLinearPatch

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
local instance instFrozenRowsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def frozenRow (M : IndependentMarking) (A : Mat) (v : OrbitSeq) (y : Resolved) (j : Fin 3) : Period :=
  M.axisGram A y j + (2:ℝ) • (A *ᵥ M.projectedRows v y j)

theorem ModeSite.area_bounds (b : ModeSite) :
    1/4 ≤ Complex.normSq b.i.areaCoefficient ∧ Complex.normSq b.i.areaCoefficient ≤ 1 := by
  cases b.i with
  | window w => norm_num [ChartIndex.areaCoefficient]
  | cap t s => cases s <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]

theorem ModeSite.frozen_balance (b : ModeSite) {M : IndependentMarking} (act : b.active M)
    (A : Mat) {v : OrbitSeq} (h : AllFrames v) {x : C2} (hx : x ∈ modeBall) (j : Fin 3) :
    balanceRow j (M.approximateTriple A b.i b.o b.r b.t x) (b.correction v x) =
      Complex.normSq b.i.areaCoefficient • M.frozenRow A v (b.point x) j +
      (2:ℝ)⁻¹ • crossRow j (b.correction v x) (b.correction v x) := by
  let p : b.i.domain := ⟨_,b.inside x hx⟩
  let F := b.i.atParam p
  have ac : b.i.param p ∈ b.i.active M.atlas.S := by
    rw [←b.i.chart_symm_param p];exact (act hx).2
  funext k
  have z := (div_eq_iff (area_nonzero b.i)).mp (h.axis_frame (M:=M) A F ac j k)
  have g := (div_eq_iff (area_nonzero b.i)).mp (M.axis_frame_gram A F ac j k)
  rw [show b.point x = b.i.param p from b.i.chart_symm_param p]
  have cv := (patchLimit_frame h b.i b.o b.r b.t x p.property).2
  simp only [balanceRow,frozenRow,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change formPfCross (patchLimit b.i b.o b.r b.t v x j) (liftTwo b.r b.t (M.axisField A F.index F.parameter.val k)) +
    (2:ℝ)⁻¹ * (formPfCross (liftTwo b.r b.t (M.axisField A F.index F.parameter.val j))
      (liftTwo b.r b.t (M.axisField A F.index F.parameter.val k)) + _) = _
  rw [cv,cross_liftTwo b.hr b.ht,cross_liftTwo b.hr b.ht,z]
  change formPfCross (M.axisField A F.index F.parameter.val j)
    (M.axisField A F.index F.parameter.val k) = _ at g
  rw [g]
  ring


variable {M : Labels → IndependentMarking} {A : Labels → Mat}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple}
  {u : Labels} {x : C2}

def responseLoad (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple)
    (p u : Labels) (y : Resolved) (j : Fin 3) : Period :=
  -fderiv ℝ (fun w => (M w).frozenRow (A w) (correctionOrbit T u) y j) u p

theorem ModeSite.response_load (b : ModeSite) (act : ∀ᶠ w in 𝓝 u, b.active (M w))
    (h : AllFrames (correctionOrbit T u)) (hx : x ∈ modeBall)
    (sm : DifferentiableAt ℝ (b.background M A) (u,x)) (p : Labels) (j : Fin 3) :
    responseRhs M A T p u b x j =
      Complex.normSq b.i.areaCoefficient • responseLoad M A T p u (b.point x) j := by
  let X := solutionField T u b x
  let W := fun w => b.background M A (w,x)
  let F := fun w => (M w).frozenRow (A w) (correctionOrbit T u) (b.point x) j
  let c := Complex.normSq b.i.areaCoefficient
  have cp : 0 < c := lt_of_lt_of_le (by norm_num) b.area_bounds.1
  let := invertibleOfNonzero cp.ne'
  have e : (fun w => balanceRow j (W w) X) =ᶠ[𝓝 u]
      (fun w => (c • F) w + (2:ℝ)⁻¹ • crossRow j X X) := by
    filter_upwards [act] with w hw
    exact b.frozen_balance hw (A w) h hx j
  have dw := sm.hasFDerivAt.comp u ((hasFDerivAt_id (𝕜:=ℝ) u).prodMk (hasFDerivAt_const x u))
  have z := DFunLike.congr_fun (e.fderiv_eq (𝕜:=ℝ)) p
  rw [balanceRow_fderiv (show DifferentiableAt ℝ W u from dw.differentiableAt)
    (differentiableAt_const X),fderiv_const_apply,fderiv_add_const,
    fderiv_const_smul_of_invertible c] at z
  have eq : fderiv ℝ W u p = fderiv ℝ (b.background M A) (u,x) (p,0) :=
    DFunLike.congr_fun dw.fderiv p
  rw [eq] at z
  simp only [balanceVariation,map_zero,_root_.zero_apply,zero_add,add_zero,
    _root_.smul_apply] at z
  change -(crossRow j X _ + (2:ℝ)⁻¹ • (_ + _)) = c • -(fderiv ℝ F u p)
  rw [smul_neg,← z]


variable {d : ℝ} {P : BackgroundScale}

theorem VariationData.response_eq (a : VariationData M A T P (closedBall 0 d))
    (hd : 0 < d) (hu : u ∈ ball (0:Labels) (d/2)) (b : ModeSite)
    (act : CommonSite M (closedBall 0 d) b) (hx : x ∈ modeBall) (p : Labels) :
    responseRhs M A T p u b x =
      Complex.normSq b.i.areaCoefficient • responseLoad M A T p u (b.point x) := by
  have v : u ∈ ball (0:Labels) d := ball_subset_ball (by linarith : d/2 ≤ d) hu
  have w := ball_subset_closedBall v
  funext j
  exact b.response_load (Eventually.mono (isOpen_ball.mem_nhds v)
    (fun _ h => act _ (ball_subset_closedBall h))) (a.row u w u w).frames hx
    ((a.background_reg hd b (u,x) ⟨hu,hx⟩).differentiableAt (by simp)) p j

theorem VariationData.response_cover (a : VariationData M A T P (closedBall 0 d))
    (hd : 0 < d) (hu : u ∈ ball (0:Labels) (d/2)) (p : Labels)
    (c : InnerCover M (closedBall 0 d)) {Y : Labels → ChartField}
    (law : ResponseLaw M A T d Y (responseRhs M A T p)) {g : Resolved → ℝ}
    (bd : ∀ y, ‖responseLoad M A T p u y‖^2 ≤ g y) (y : Resolved) :
    ‖siteSymbol M A T u (c.site y) ((c.site y).coord y)
      (Y u (c.site y) ((c.site y).coord y))‖^2 ≤ g y := by
  let b := c.site y
  have act := c.active _ (c.used y)
  have e := law.eq b act (u,b.coord y) ⟨hu,(c.reg y).2⟩
  change siteSymbol M A T u b (b.coord y) (Y u b (b.coord y)) = responseRhs M A T p u b (b.coord y) at e
  rw [e,a.response_eq hd hu b act (c.reg y).2 p,b.point_coord (c.reg y),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _)]
  exact (pow_le_pow_left₀ (mul_nonneg (Complex.normSq_nonneg _) (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) b.area_bounds.2) 2).trans (bd y)

end Ricci5.Kummer.Forms.IndependentMarking
