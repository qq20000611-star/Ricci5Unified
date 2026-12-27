import Ricci5.KummerOrbitExceptionalFibreMass

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


private theorem linear_d {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : C2 →L[ℝ] F) (x : C2) : HasFDerivAt L L x := L.hasFDerivAt

private theorem linear_comp_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : C2 →L[ℝ] F) {f : ℝ → C2} {v : C2} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => L (f s)) (L v) t := L.hasFDerivAt.comp_hasDerivAt t h

def insertion : C2 →L[ℝ] Two →L[ℝ] Cot :=
  LinearMap.toContinuousLinearMap {
    toFun := insertDir
    map_add' := by
      intro v w
      apply ContinuousLinearMap.ext
      intro B
      apply ContinuousLinearMap.ext
      intro u
      simp only [_root_.add_apply,insertDir_apply,←twoEvaluation_apply,map_add,LinearMap.add_apply]
    map_smul' := by
      intro c v
      apply ContinuousLinearMap.ext
      intro B
      apply ContinuousLinearMap.ext
      intro u
      simp only [_root_.smul_apply,insertDir_apply,←twoEvaluation_apply,map_smul,
        LinearMap.smul_apply,RingHom.id_apply] }

def fibreMap (t : ℝ) := stretchMap 1 t
def normalMap := stretchMap 0 1

theorem fibreMap_deriv (t : ℝ) : HasDerivAt fibreMap normalMap t := by
  have e : fibreMap = fun s : ℝ => stretchMap 1 0 + s • normalMap := by
    funext s
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨a,b⟩ := v; simp [fibreMap,normalMap,stretchMap]
  rw [e]
  simpa using (((hasDerivAt_id t).smul_const normalMap).const_add (stretchMap 1 0))

theorem fibreMap_point (t : ℝ) (x : C2) :
    HasDerivAt (fun s => fibreMap s x) (normalMap x) t := by
  simpa using (fibreMap_deriv t).clm_apply (hasDerivAt_const t x)

def fibrePull (U : C2 → Two) (t : ℝ) (x : C2) :=
  (U (fibreMap t x)).compContinuousLinearMap (fibreMap t)

def fibreOne (U : C2 → Two) (t : ℝ) : One C2 ℝ := fun x =>
  (insertion (normalMap x) (U (fibreMap t x))).comp (fibreMap t)

variable {U : C2 → Two} {t : ℝ} {x : C2}

theorem fibreOne_rate (h : DifferentiableAt ℝ U (fibreMap t x)) (u v : C2) :
    fderiv ℝ (fibreOne U t) x u v =
      (fderiv ℝ U (fibreMap t x) (fibreMap t u)) ![normalMap x,fibreMap t v] +
      U (fibreMap t x) ![normalMap u,fibreMap t v] := by
  have di : HasFDerivAt (fun z => insertion (normalMap z)) (insertion.comp normalMap) x :=
    linear_d (F:=Two →L[ℝ] Cot) (insertion.comp normalMap) x
  have p := (di.clm_apply
    (h.hasFDerivAt.comp x (fibreMap t).hasFDerivAt)).clm_comp (hasFDerivAt_const (fibreMap t) x)
  unfold fibreOne
  simp only [Function.comp_def] at p
  rw [p.fderiv]
  simp [insertion,insertDir_apply]

theorem fibreOne_d (h : DifferentiableAt ℝ U (fibreMap t x))
    (cl : extDeriv U (fibreMap t x) = 0) (u v : C2) :
    dOne (fibreOne U t) x ![u,v] =
      U (fibreMap t x) ![normalMap u,fibreMap t v] +
      (fderiv ℝ U (fibreMap t x) (normalMap x)) ![fibreMap t u,fibreMap t v] +
      U (fibreMap t x) ![fibreMap t u,normalMap v] := by
  have p : DifferentiableAt ℝ (fibreOne U t) x :=
    ((insertion.comp normalMap).differentiableAt.clm_apply
      (h.comp x (fibreMap t).differentiableAt)).clm_comp (differentiableAt_const _)
  have a := DFunLike.congr_fun (cartan2 h cl (normalMap x)) ![fibreMap t u,fibreMap t v]
  have k := (insertDir (normalMap x)).hasFDerivAt.comp (fibreMap t x) h.hasFDerivAt
  simp only [Function.comp_def] at k
  rw [dOne_apply k.differentiableAt,k.fderiv] at a
  simp only [ContinuousLinearMap.comp_apply,insertDir_apply] at a
  rw [dOne_apply p,fibreOne_rate h,fibreOne_rate h,←a,
    show U (fibreMap t x) ![normalMap v,fibreMap t u] =
      -U (fibreMap t x) ![fibreMap t u,normalMap v] from twoEvaluation_skew _ _ _]
  ring

theorem fibrePull_deriv (h : DifferentiableAt ℝ U (fibreMap t x))
    (cl : extDeriv U (fibreMap t x) = 0) :
    HasDerivAt (fun s => fibrePull U s x) (dOne (fibreOne U t) x) t := by
  have a := h.hasFDerivAt.comp_hasDerivAt t (fibreMap_point t x)
  have b := (a.differentiableAt.continuousAlternatingMapCompContinuousLinearMap
    (fibreMap_deriv t).differentiableAt).hasDerivAt
  change HasDerivAt (fun s => fibrePull U s x) _ t at b
  suffices e : dOne (fibreOne U t) x = deriv (fun s => fibrePull U s x) t by rw [e]; exact b
  ext w
  let u := w 0
  let v := w 1
  have iu := linear_comp_deriv (F:=Two →L[ℝ] Cot) insertion (fibreMap_point t u)
  have r := (iu.clm_apply a).clm_apply
    (fibreMap_point t v)
  have l := ((insertDir u).hasFDerivAt.comp_hasDerivAt t b).clm_apply (hasDerivAt_const t v)
  rw [show w = ![u,v] by funext i;fin_cases i <;> rfl,fibreOne_d h cl]
  have ie (y : C2) : insertion y = insertDir y := rfl
  simp only [Function.comp_def,ie,_root_.add_apply,insertDir_apply] at r
  simp only [Function.comp_def,map_zero,add_zero,insertDir_apply] at l
  have ev (s : ℝ) : fibrePull U s x ![u,v] = U (fibreMap s x) ![fibreMap s u,fibreMap s v] := by
    change U _ (fibreMap s ∘ ![u,v]) = _
    congr 1
    funext i; fin_cases i <;> rfl
  simp_rw [ev] at l
  exact r.unique l

end Ricci5.Kummer.Forms.IndependentMarking
