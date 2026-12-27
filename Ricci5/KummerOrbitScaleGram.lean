import Ricci5.KummerOrbitScaleModels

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
local instance instScaleGramTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {d D : ℝ}

theorem axis_frame_gram (M : IndependentMarking) (A : Mat) {y : Resolved}
    (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S) (i j : Fin 3) :
    let T := fun k => M.markedTest (axis (A k)) F.index F.parameter.val
    framePair F (T i) (T j) = M.axisGram A y i j := by
  intro T
  let G := M.atlas.frame y
  have hg := M.atlas.frame_active y
  let R := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
  have e := cross_transform (T:=R)
    ((M.marked_regular (e:=axis (A i)) rfl).natural F G hf hg)
    ((M.marked_regular (e:=axis (A j)) rfl).natural F G hf hg)
  rw [M.axis_gram_pf]
  apply (div_eq_div_iff (area_nonzero F.index) (area_nonzero G.index)).mpr
  rw [e,area_jacobian F G]
  unfold R
  ring

attribute [local instance] ScaleChart.inst

theorem ScaleChart.model_gram (b : ScaleChart d D) {x : C2} (hx : x ∈ modeBall) (j k : Fin 3) :
    formPfCross (b.model x j) (b.model x k) / (2 * Complex.normSq b.i.areaCoefficient) =
      b.M.axisGram b.A (b.i.chart.symm (zoom b.o b.r b.t x)) j k := by
  have h := b.dom (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)
    (ball_subset_closedBall hx))
  let p : b.i.domain := ⟨zoom b.o b.r b.t x,b.i.chart_target ▸ h.1⟩
  have act : b.i.param p ∈ b.i.active b.M.atlas.S := by
    rw [←b.i.chart_symm_param p];exact h.2
  unfold model approximateTriple
  rw [cross_liftTwo b.rp b.tp,show b.i.chart.symm (zoom b.o b.r b.t x) = b.i.param p from
    b.i.chart_symm_param p]
  exact b.M.axis_frame_gram b.A (b.i.atParam p) act j k

def ScaleChart.seed (b : ScaleChart d D) := @zoomSeed _ b.M b.i b.inst b.o b.r b.t b.A

def ScaleChart.undo (b : ScaleChart d D) : Period →L[ℝ] Period :=
  (2 * Complex.normSq b.i.areaCoefficient) • (Matrix.toLin' b.A).toContinuousLinearMap

theorem ScaleChart.balance_seed (b : ScaleChart d D) {x : C2} (hx : x ∈ modeBall) (j : Fin 3) :
    balanceRow j (b.model x) 0 = Complex.normSq b.i.areaCoefficient • (1:Mat) j -
      b.undo (b.seed j x) := by
  let y := b.i.chart.symm (zoom b.o b.r b.t x)
  have e : b.A * (intersection b.p * b.Aᵀ) = 1 := (mul_assoc _ _ _).symm.trans b.hn
  have inv : b.A * b.A⁻¹ = 1 := by rw [Matrix.inv_eq_right_inv e];exact e
  have val : b.undo (b.seed j x) = (2 * Complex.normSq b.i.areaCoefficient) •
      b.M.gramForcing b.A originTriple.val y j := by
    change (2 * Complex.normSq b.i.areaCoefficient) • (b.A *ᵥ (b.A⁻¹ *ᵥ b.M.gramForcing b.A originTriple.val y j)) = _
    rw [mulVec_mulVec,inv,one_mulVec]
  rw [val,gramForcing,b.M.origin_quadratic]
  funext k
  have g := (div_eq_iff (area_nonzero b.i)).mp (b.model_gram hx j k)
  simp only [balanceRow,map_zero,_root_.zero_apply,zero_add,add_zero,sub_zero,
    Matrix.smul_apply,Matrix.sub_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  change (2:ℝ)⁻¹ * formPfCross (b.model x j) (b.model x k) = _
  rw [g]
  unfold y
  ring


theorem ScaleChart.model_smooth (b : ScaleChart d D) (x : C2) : ContDiffAt ℝ ∞ b.model x := by
  have act : b.model = matrixAct b.A ∘ b.M.scaledFrame b.i b.o b.r b.t := by
    funext z j
    rw [model,approximateTriple,axis,←b.M.plane_value]
    simp only [markedPlane,tripleMap,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul]
    rfl
  rw [act]
  exact (matrixAct b.A).contDiff.contDiffAt.comp x (b.M.scaledFrame_smooth _ _ _ _ x)

theorem ScaleChart.undo_norm (b : ScaleChart d D) (v : Period) : ‖b.undo v‖ ≤ 12 * ‖v‖ := by
  have area : 2 * Complex.normSq b.i.areaCoefficient ≤ 2 := by
    cases b.i with
    | window _ => norm_num [ChartIndex.areaCoefficient]
    | cap _ s => cases s <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
  change ‖(2 * Complex.normSq b.i.areaCoefficient) • (b.A *ᵥ v)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))]
  have z : ‖b.A *ᵥ v‖ ≤ 6 * ‖v‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 6*‖v‖)).mpr
    intro j
    have a (k : Fin 3) : ‖b.A j k‖ ≤ 2 := by
      have l := b.M.normalizer_row_sq b.h b.hn b.det j
      simp only [dotProduct,Fin.sum_univ_three] at l
      rw [Real.norm_eq_abs,abs_le]
      fin_cases k <;> simp <;> constructor <;>
        nlinarith [sq_nonneg (b.A j 0),sq_nonneg (b.A j 1),sq_nonneg (b.A j 2)]
    have u (k) : ‖b.A j k * v k‖ ≤ 2*‖v‖ := by
      rw [norm_mul]
      exact mul_le_mul (a k) (norm_le_pi_norm v k) (norm_nonneg _) (by norm_num)
    simp only [mulVec,dotProduct,Fin.sum_univ_three]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (u 0) (u 1))) (u 2)).trans (by linarith))
  exact (mul_le_mul area z (norm_nonneg _) (by norm_num)).trans (by linarith)

theorem ScaleChart.forcing_row (b : ScaleChart d D) {x : C2} (hx : x ∈ modeBall)
    (j : Fin 3) (sm : ContDiffAt ℝ ∞ (b.seed j) x) (v : C2) :
    tangentRhs ((b.model x,0),along v b.model x) j = b.undo (along v (b.seed j) x) := by
  let C := Complex.normSq b.i.areaCoefficient • (1:Mat) j
  have eq : (fun z => balanceRow j (b.model z) 0) =ᶠ[𝓝 x]
      (fun _ => C) - b.undo ∘ b.seed j := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact b.balance_seed hy j
  have g := DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) v
  rw [balanceRow_fderiv (b.model_smooth x |>.differentiableAt (by simp)) (differentiableAt_const (0:ChartTriple)),
    fderiv_sub (differentiableAt_const _) ((b.undo.contDiff.contDiffAt.comp x sm).differentiableAt
      (by simp)),fderiv_const_apply,fderiv_const_apply,zero_sub] at g
  have e := jet_linear [v] b.undo sm
  change fderiv ℝ (b.undo ∘ b.seed j) x v = _ at e
  simp only [balanceVariation,_root_.neg_apply,
    map_zero,_root_.zero_apply,add_zero,zero_add,e] at g
  simp only [tangentRhs,map_zero,_root_.zero_apply,zero_add,along]
  exact neg_eq_iff_eq_neg.mpr g

end Ricci5.Kummer.Forms.IndependentMarking
