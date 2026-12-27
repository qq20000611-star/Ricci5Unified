import Ricci5.KummerWedgeCoordinates
import Ricci5.KummerMarkedDefiniteness
import Ricci5.KummerCohomologyNormalization

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The wedge matrix of the actual marked two-forms in the fixed canonical
volume on the Kummer resolution. No unspecified transported frame occurs
in either the pointwise identity or the integrated normalization. -/
noncomputable section
open Function Matrix MeasureTheory
open scoped Quaternion
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame

theorem Marking.cap_pf_coordinates (M : Marking) (b : Tip) (s : Bool) (x : C2)
    (e : ℍ) (he : e.re=0) :
    4*pf (M.field e (.cap b s) x) oriented=Quaternion.normSq e+
      (capD M.scale.a M.scale.S x-1)*(star M.rotation*e*M.rotation).imI^2 := by
  obtain ⟨t,y,F,vol,hr,h⟩ := M.cap_transport_volume b s x
  let B := dOne (referenceOne M.scale (.cap b t) (star M.rotation*e*M.rotation)) y
  have pull : pf (M.field e (.cap b s) x) oriented=
      pf (fun u v => B ![u,v]) (F.toContinuousLinearMap ∘ oriented) := by
    simp only [pf,h,B,Function.comp_apply]
    rfl
  rw [pull,pf_under_map,vol,one_mul,rotated_pf M.scale b t M.unit he]
  simp only [capD,hr]

/-- The canonical-volume density evaluated on an arbitrary active coordinate frame. -/
def Marking.squareInFrame (M : Marking) {y : Resolved} (F : SurfaceFrame y) (e : ℍ) : ℝ :=
  pf (fun u v => M.form e y (F.components.symm u) (F.components.symm v)) oriented/
    Complex.normSq F.index.areaCoefficient

theorem Marking.squareInFrame_eq (M : Marking) {y : Resolved} (F : SurfaceFrame y)
    (hf : y∈F.index.active M.scale.S) (e : ℍ) (he : e.re=0) :
    M.squareInFrame F e=Quaternion.normSq e+
      (M.scale.relativeDensity y-1)*(star M.rotation*e*M.rotation).imI^2 := by
  have pull (u v : C2) : M.form e y (F.components.symm u) (F.components.symm v)=
      M.field e F.index F.parameter.val u v := by
    rw [M.form_in_frame he F hf]; simp
  unfold squareInFrame
  simp_rw [pull]
  obtain ⟨i,p,rfl⟩ := F
  cases i with
  | window t =>
    change pf (fun u v => dOne _ p.val ![u,v]) oriented / Complex.normSq (1:ℂ)=_
    rw [window_pf,M.scale.relativeDensity_exterior hf,Quaternion.normSq_def',he]
    simp
  | cap b s =>
    change pf (M.field e (.cap b s) p.val) oriented/Complex.normSq (ChartIndex.cap b s).areaCoefficient=
      Quaternion.normSq e+(M.scale.relativeDensity (chartParam b s p)-1)*_
    have d : Complex.normSq (ChartIndex.cap b s).areaCoefficient=1/4 := by
      cases s <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
    rw [d,M.scale.relativeDensity_cap b s p]
    linarith only [M.cap_pf_coordinates b s p.val e he]

namespace Gram
open CapVolume

def geometricInFrame (M : Marking) {y : Resolved} (F : SurfaceFrame y) : TripleMatrix :=
  fun i j => (M.squareInFrame F (component i+component j)-
    M.squareInFrame F (component i)-M.squareInFrame F (component j))/2

def geometric (M : Marking) (y : Resolved) : TripleMatrix := geometricInFrame M (M.scale.frame y)

theorem geometricInFrame_eq (M : Marking) {p : Period} (hh : 0<horizontal p)
    (hM : M.rotation=PeriodFrame.lift p) {y : Resolved} (F : SurfaceFrame y)
    (hf : y∈F.index.active M.scale.S) : geometricInFrame M F=raw (M.scale.relativeDensity y) p := by
  ext i j
  have n (l : Fin 3) : Quaternion.normSq (component l)=1 := by
    fin_cases l <;> simp (config := {decide:=true}) [component,imaginary,Quaternion.normSq_def']
  have cross : Quaternion.normSq (component i+component j)=2+2*(if i=j then (1:ℝ) else 0) := by
    fin_cases i <;> fin_cases j <;> simp (config := {decide:=true}) [component,imaginary,Quaternion.normSq_def'] <;> norm_num
  simp only [geometricInFrame,M.squareInFrame_eq F hf (component i) rfl,
    M.squareInFrame_eq F hf (component j) rfl,
    M.squareInFrame_eq F hf (component i+component j) (by simp [component,imaginary]),
    hM,mul_add,add_mul,Quaternion.imI_add,frame_component hh,cross,n,raw,unitCoord]
  ring

theorem geometric_eq (M : Marking) {p : Period} (hh : 0<horizontal p)
    (hM : M.rotation=PeriodFrame.lift p) (y : Resolved) :
    geometric M y=raw (M.scale.relativeDensity y) p :=
  geometricInFrame_eq M hh hM _ (M.scale.frame_active y)

theorem normalized_geometric_integral (M : Marking) {p : Period} (hh : 0<horizontal p)
    (hM : M.rotation=PeriodFrame.lift p) (i j : Fin 3) :
    (∫ y, (basisChange M.scale p*geometric M y*(basisChange M.scale p).transpose) i j ∂flatMeasure)
      =(1 : TripleMatrix) i j := by
  simp_rw [geometric_eq M hh hM]
  exact changed_wedge_integral M.scale (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _))) i j

end Gram
end Ricci5.Kummer.Forms
