import Ricci5.KummerOrbitExceptionalTensorGram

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


theorem compact_slice_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ] {f g : ℝ → E → ℝ} {S : Set E}
    (hk : IsCompact S) (cf : ∀ t, Continuous (f t))
    (cg : Continuous (Function.uncurry g)) (supp : ∀ t x, x ∉ S → f t x = 0)
    (der : ∀ x t, HasDerivAt (fun r => f r x) (g t x) t) (s : ℝ) :
    HasDerivAt (fun t => ∫ x, f t x ∂μ) (∫ x, g s x ∂μ) s := by
  obtain ⟨C,bd⟩ := ((isCompact_closedBall s 1).prod hk).exists_bound_of_continuousOn cg.continuousOn
  have ic : HasCompactSupport (f s) := HasCompactSupport.intro hk (supp s)
  have it : Integrable (S.indicator (fun _ => C)) μ :=
    (integrable_indicator_iff hk.measurableSet).mpr (continuous_const.continuousOn.integrableOn_compact hk)
  have b (x : E) (t : ℝ) (ht : t ∈ ball s 1) : ‖g t x‖ ≤ S.indicator (fun _ => C) x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact bd (t,x) ⟨ball_subset_closedBall ht,hx⟩
    · have a := der x t
      rw [show (fun r => f r x) = fun _ => (0:ℝ) from funext fun r => supp r x hx] at a
      rw [indicator_of_notMem hx,a.unique (hasDerivAt_const t (0:ℝ)),norm_zero]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
    (F:=f) (F':=g) (s:=ball s 1) (ball_mem_nhds _ zero_lt_one)
    (Eventually.of_forall fun t => (cf t).aestronglyMeasurable)
    ((cf s).integrable_of_hasCompactSupport ic)
    (cg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ b) it (ae_of_all _ fun x t _ => der x t)).2

def verticalEval : Two →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ ((0,Complex.I):C2)).comp (insertDir (0,1))

theorem verticalEval_apply (U : Two) : verticalEval U = U ![(0,1),(0,Complex.I)] :=
  insertDir_apply _ _ _

def fibreMass (U : C2 → Two) (z : ℂ) := ∫ w : ℂ, verticalEval (U (z,w))

theorem fibre_curl {U : C2 → Two} (sm : ContDiff ℝ ∞ U) (cl : extDeriv U = 0)
    {R : ℝ} (supp : ∀ z w : ℂ, R < ‖w‖ → U (z,w) = 0) (z : ℂ) (v : C2) :
    (∫ w : ℂ, verticalEval (fderiv ℝ U (z,w) v)) = 0 := by
  let L := fun w : ℂ => (z,w)
  let a := insertDir v ∘ U
  have sl : ContDiff ℝ ∞ L := contDiff_const.prodMk contDiff_id
  have sa : ContDiff ℝ ∞ a := (insertDir v).contDiff.comp sm
  have c : HasCompactSupport (pullOne L a) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:ℂ) R)
    intro w hw
    have r := lt_of_not_ge (fun h => hw (mem_closedBall_zero_iff.mpr h))
    simp [pullOne,a,L,supp z w r]
  have k := (plane_compact (contDiff_iff_contDiffAt.mpr
    (fun _ => pullOne_smoothAt sl.contDiffAt sa.contDiffAt)) c).2
  have e (w : ℂ) : planeCurl (pullOne L a) w = verticalEval (fderiv ℝ U (z,w) v) := by
    have d : fderiv ℝ L w = (0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ) := by
      exact ((hasFDerivAt_const (𝕜:=ℝ) z w).prodMk (hasFDerivAt_id _)).fderiv
    rw [planeCurl,dOne_pull sl.contDiffAt sa.contDiffAt,d,verticalEval_apply,
      ←cartan2 (sm.differentiable (by simp) (z,w)) (by rw [cl];rfl) v]
    rfl
  simp_rw [e] at k
  exact k

theorem fibreMass_constant {U : C2 → Two} (sm : ContDiff ℝ ∞ U) (cl : extDeriv U = 0)
    {R : ℝ} (supp : ∀ z w : ℂ, R < ‖w‖ → U (z,w) = 0) (z : ℂ) :
    fibreMass U z = fibreMass U 0 := by
  let f (t : ℝ) (w : ℂ) := verticalEval (U (t • z,w))
  let g (t : ℝ) (w : ℂ) := verticalEval (fderiv ℝ U (t • z,w) (z,0))
  have cf (t) : Continuous (f t) :=
    verticalEval.continuous.comp (sm.continuous.comp (continuous_const.prodMk continuous_id))
  have cg : Continuous (Function.uncurry g) := verticalEval.continuous.comp
    (((sm.continuous_fderiv (by simp)).comp ((continuous_fst.smul continuous_const).prodMk
      continuous_snd)).clm_apply continuous_const)
  have cp (t : ℝ) (w : ℂ) (hw : w ∉ closedBall (0:ℂ) R) : f t w = 0 := by
    have r := lt_of_not_ge (fun h => hw (mem_closedBall_zero_iff.mpr h))
    simp [f,supp _ w r]
  have der (w : ℂ) (t : ℝ) : HasDerivAt (fun r => f r w) (g t w) t := by
    have p : HasDerivAt (fun r : ℝ => (r • z,w)) (z,0) t := by
      simpa using (((hasDerivAt_id t).smul_const z).prodMk (hasDerivAt_const t w))
    exact verticalEval.hasFDerivAt.comp_hasDerivAt t
      ((sm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t p)
  have d (t : ℝ) : HasDerivAt (fun r => ∫ w, f r w) 0 t := by
    have h := compact_slice_derivative (μ:=volume) (isCompact_closedBall _ R) cf cg cp der t
    rw [show (∫ w, g t w) = 0 from fibre_curl sm cl supp (t • z) (z,0)] at h
    exact h
  have eq := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
  simpa only [f,one_smul,zero_smul,fibreMass] using eq

theorem exceptional_fibre_support (M : IndependentMarking) (b : Tip) (s : Bool)
    (z w : ℂ) (h : 2*(M.tip b).scale.S < ‖w‖) :
    M.exceptionalSeed b (.cap b s) (z,w) = 0 := by
  apply M.exceptional_exterior
  exact h.trans_le (le_mul_of_one_le_right (norm_nonneg w)
    (le_add_of_nonneg_right (Complex.normSq_nonneg z)))

theorem exceptional_fibre_constant (M : IndependentMarking) (b : Tip) (s : Bool) (z : ℂ) :
    fibreMass (M.exceptionalSeed b (.cap b s)) z = fibreMass (M.exceptionalSeed b (.cap b s)) 0 :=
  fibreMass_constant (M.exceptional_closed b _).1 (M.exceptional_closed b _).2
    (M.exceptional_fibre_support b s) z

end Ricci5.Kummer.Forms.IndependentMarking
