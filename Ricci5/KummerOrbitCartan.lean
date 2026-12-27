import Ricci5.KummerOrbitLocalSymbol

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



open ContinuousAlternatingMap
abbrev Cot := C2 →L[ℝ] ℝ

def insertDir (v : C2) : Two →L[ℝ] Cot :=
  let _ := two_finite
  LinearMap.toContinuousLinearMap {
    toFun := fun B : Two =>
      (ofSubsingletonLIE (𝕜:=ℝ) (E:=C2) (F:=ℝ) (0:Fin 1)).symm (B.curryLeft v)
    map_add' := by intro A B; rfl
    map_smul' := by intro c B; rfl }

theorem insertDir_apply (v : C2) (B : Two) (w : C2) : insertDir v B w = B ![v,w] := by
  change B (Matrix.vecCons v (fun _ : Fin 1 => w)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

def wedgeBy : Cot →L[ℝ] Cot →L[ℝ] Two :=
  LinearMap.toContinuousLinearMap {
    toFun := fun ξ => (simpleLinear ξ).toContinuousLinearMap
    map_add' := by
      intro ξ η
      ext a t
      have ht : t = ![t 0,t 1] := by funext j; fin_cases j <;> rfl
      change simpleTwo (ξ+η) a t = simpleTwo ξ a t + simpleTwo η a t
      rw [ht,simpleTwo_eval,simpleTwo_eval,simpleTwo_eval]
      simp only [_root_.add_apply];ring
    map_smul' := by
      intro c ξ
      ext a t
      have ht : t = ![t 0,t 1] := by funext j; fin_cases j <;> rfl
      change simpleTwo (c • ξ) a t = c * simpleTwo ξ a t
      rw [ht,simpleTwo_eval,simpleTwo_eval]
      simp only [_root_.smul_apply,smul_eq_mul];ring }

theorem cartan2 {B : C2 → Two} {x : C2} (hb : DifferentiableAt ℝ B x)
    (closed : extDeriv B x = 0) (v : C2) :
    dOne (fun z => insertDir v (B z)) x = fderiv ℝ B x v := by
  have di := (insertDir v).hasFDerivAt.comp x hb.hasFDerivAt
  ext t
  have ht : t = ![t 0,t 1] := by funext j; fin_cases j <;> rfl
  change dOne (insertDir v ∘ B) x t = _
  rw [ht,dOne_apply di.differentiableAt]
  change fderiv ℝ (insertDir v ∘ B) x (t 0) (t 1) -
    fderiv ℝ (insertDir v ∘ B) x (t 1) (t 0) = _
  rw [di.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    insertDir_apply,insertDir_apply]
  have e := DFunLike.congr_fun closed ![v,t 0,t 1]
  rw [extDeriv_apply hb] at e
  simp [fderiv_continuousAlternatingMap_apply_const_apply hb,Fin.sum_univ_succ] at e
  have e₁ : (1 : Fin 3).removeNth ![v,t 0,t 1] = ![v,t 1] := by
    funext i;fin_cases i <;> rfl
  have e₂ : (2 : Fin 3).removeNth ![v,t 0,t 1] = ![v,t 0] := by
    funext i;fin_cases i <;> rfl
  rw [e₁,e₂] at e
  linarith only [e]

def cartanCut (χ : C2 → ℝ) (v : C2) (B : C2 → Two) : One C2 ℝ :=
  fun x => χ x • insertDir v (B x)

theorem cartanCut_deriv {χ : C2 → ℝ} {B : C2 → Two} {x : C2}
    (hc : DifferentiableAt ℝ χ x) (hb : DifferentiableAt ℝ B x)
    (closed : extDeriv B x = 0) (v : C2) :
    dOne (cartanCut χ v B) x =
      χ x • fderiv ℝ B x v + wedgeBy (fderiv ℝ χ x) (insertDir v (B x)) := by
  let a := fun z => insertDir v (B z)
  have da : DifferentiableAt ℝ a x := (insertDir v).differentiableAt.comp x hb
  rw [←cartan2 hb closed v]
  change dOne (χ • a) x = χ x • dOne a x + simpleTwo (fderiv ℝ χ x) (a x)
  ext t
  have ht : t = ![t 0,t 1] := by funext j; fin_cases j <;> rfl
  rw [ht,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    dOne_apply (hc.smul da),dOne_apply da,simpleTwo_eval,fderiv_smul hc da]
  simp
  ring

def cartanError (P : C2 → WedgeRows) (χ : C2 → ℝ) (v x : C2) : WedgeRows :=
  (P x).comp ((wedgeBy (fderiv ℝ χ x)).comp (insertDir v)) - χ x • fderiv ℝ P x v

theorem cartanRows {P : C2 → WedgeRows} {χ : C2 → ℝ} {B : C2 → Two} {x : C2}
    (hp : DifferentiableAt ℝ P x) (hc : DifferentiableAt ℝ χ x) (hb : DifferentiableAt ℝ B x)
    (closed : extDeriv B x = 0) (v : C2) :
    P x (dOne (cartanCut χ v B) x) - cartanError P χ v x (B x) =
      χ x • fderiv ℝ (fun z => P z (B z)) x v := by
  rw [cartanCut_deriv hc hb closed,cartanError,map_add,map_smul,fderiv_clm_apply hp hb]
  simp only [_root_.sub_apply,ContinuousLinearMap.comp_apply,
    _root_.smul_apply,_root_.add_apply,ContinuousLinearMap.flip_apply,
    smul_add]
  abel

end Ricci5.Kummer.Forms.IndependentMarking
