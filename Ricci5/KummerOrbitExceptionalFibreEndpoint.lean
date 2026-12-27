import Ricci5.KummerOrbitExceptionalHomotopy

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


def boltTrace (U : C2 → Two) (z : ℂ) := U (z,0) ![boltInc 1,boltInc Complex.I]

theorem fibrePull_apply (U : C2 → Two) (t : ℝ) (x v w : C2) :
    fibrePull U t x ![v,w] = U (fibreMap t x) ![fibreMap t v,fibreMap t w] := by
  change U _ (fibreMap t ∘ ![v,w]) = _
  congr 1
  funext i; fin_cases i <;> rfl

theorem fibrePull_zero_cross (U : C2 → Two) (x : C2) (V : Two) :
    formPfCross (fibrePull U 0 x) V = boltTrace U x.1 * verticalEval V := by
  have h (v : C2) : fibreMap 0 v = (v.1,0) := by
    obtain ⟨a,b⟩ := v
    simp [fibreMap,stretchMap]
  simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,fibrePull_apply,
    h,oriented,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,verticalEval_apply,boltTrace]
  simp only [←twoEvaluation_apply,show ((0:ℂ),(0:ℂ)) = (0:C2) from rfl,map_zero]
  change _ = twoEvaluation (U (x.1,0)) (1,0) (Complex.I,0) * _
  ring

theorem exceptional_vertical_change (M : IndependentMarking) (b : Tip) (s : Bool) {w : ℂ}
    (hw : w ≠ 0) :
    verticalEval (M.exceptionalSeed b (.cap b (!s)) (1,w)) =
      verticalEval (M.exceptionalSeed b (.cap b s) (1,w)) := by
  have e (m : IndependentMarking) :
      m.markedTest (component 0) (.cap b (!s)) (1,w) ![(0,1),(0,Complex.I)] =
      m.markedTest (component 0) (.cap b s) (1,w) ![(0,1),(0,Complex.I)] := by
    have hp : ((1,w):C2).1 ≠ 0 := one_ne_zero
    have t := cap_affine_regular (m.tip b).scale (m.tip b).unit (m.tip b).band
      (component 0) b s hp hw (0,1) (0,Complex.I)
    rw [change_derivative hp,change_derivative hp] at t
    simp only [markedTest,field,index]
    rw [bundled_apply ((m.tip b).field_exact _ (.cap b (!s)) _),
      bundled_apply ((m.tip b).field_exact _ (.cap b s) _)]
    simpa [affineChange,Marking.field] using t
  simp only [verticalEval_apply,exceptionalSeed,Pi.smul_apply,Pi.sub_apply,
    ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.sub_apply,e]

theorem exceptional_vertical_mass (M : IndependentMarking) (b : Tip) (s : Bool) (z : ℂ) :
    fibreMass (M.exceptionalSeed b (.cap b s)) z =
      fibreMass (M.exceptionalSeed b (.cap b false)) 0 := by
  rw [M.exceptional_fibre_constant b s z]
  cases s
  · rfl
  rw [←M.exceptional_fibre_constant b true 1,←M.exceptional_fibre_constant b false 1]
  apply integral_congr_ae
  have ne : ∀ᵐ w : ℂ, w ≠ 0 := by simp [ae_iff]
  filter_upwards [ne] with w hw
  exact M.exceptional_vertical_change b false hw

def fibreFactor (M : IndependentMarking) (b : Tip) : ℝ :=
  (Measure.addHaarScalarFactor windowHaar ((volume : Measure ℂ).prod volume) : ℝ) *
    fibreMass (M.exceptionalSeed b (.cap b false)) 0

theorem exceptional_push (M : IndependentMarking) (b : Tip) (s : Bool) {f : ℂ → ℝ}
    (hf : Continuous f) (cf : HasCompactSupport f) :
    (∫ x, f x.1 * verticalEval (M.exceptionalSeed b (.cap b s) x) ∂windowHaar) =
      M.fibreFactor b * ∫ z, f z := by
  let U := M.exceptionalSeed b (.cap b s)
  let g := fun x : C2 => f x.1 * verticalEval (U x)
  have cg : Continuous g := (hf.comp continuous_fst).mul
    (verticalEval.continuous.comp (M.exceptional_closed b _).1.continuous)
  have cs : HasCompactSupport g := by
    apply HasCompactSupport.intro (cf.isCompact.prod
      (isCompact_closedBall (0:ℂ) (2*(M.tip b).scale.S)))
    rintro ⟨z,w⟩ hw
    by_cases hz : z ∈ tsupport f
    · have a : 2*(M.tip b).scale.S < ‖w‖ := lt_of_not_ge fun l =>
        hw ⟨hz,mem_closedBall_zero_iff.mpr l⟩
      simp [g,U,M.exceptional_fibre_support b s z w a]
    · simp [g,image_eq_zero_of_notMem_tsupport hz]
  have i := cg.integrable_of_hasCompactSupport (μ:=(volume : Measure ℂ).prod volume) cs
  change (∫ x, g x ∂windowHaar) = _
  rw [Measure.isAddLeftInvariant_eq_smul windowHaar ((volume : Measure ℂ).prod volume),
    integral_smul_nnreal_measure,integral_prod _ i]
  have e (z : ℂ) : (∫ w : ℂ, g (z,w)) =
      f z * fibreMass (M.exceptionalSeed b (.cap b false)) 0 := by
    dsimp only [g]
    rw [integral_const_mul]
    exact congrArg (f z * ·) (M.exceptional_vertical_mass b s z)
  simp_rw [e]
  rw [integral_mul_const,fibreFactor,NNReal.smul_def,smul_eq_mul]
  ring

theorem fibre_endpoint (M : IndependentMarking) (b : Tip) (s : Bool)
    (U : C2 → Two) {f : ℂ → ℝ} (hf : Continuous f) (cf : HasCompactSupport f)
    (hc : Continuous (boltTrace U)) :
    (∫ x, f x.1 * formPfCross (fibrePull U 0 x) (M.exceptionalSeed b (.cap b s) x) ∂windowHaar) =
      M.fibreFactor b * ∫ z, f z * boltTrace U z := by
  simp only [fibrePull_zero_cross,←mul_assoc]
  exact M.exceptional_push b s (hf.mul hc) cf.mul_right

end Ricci5.Kummer.Forms.IndependentMarking
