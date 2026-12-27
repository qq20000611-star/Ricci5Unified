import Ricci5.KummerHodgeAffineSymbol
import Ricci5.EguchiHansonScaleInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! At every point of a unit affine cap chart, a determinant-one complex
linear frame puts the half inverse metric in the same diagonal form. The
center is a parameter; it is held constant when differentiating a form. -/
noncomputable section
open Set
namespace Ricci5.Kummer.CenteredCap
open CanonicalForm Wirtinger ChartCompactness HodgeAffine EHMaximum

def tilt (p : C2) : ℂ := (horizontal p).2
def gain (p : C2) : ℝ := CapMetric.weight p.1 / Real.sqrt (Q 1 p)

theorem gain_pos (p : C2) : 0<gain p :=
  div_pos (CapMetric.weight_pos _) (Real.sqrt_pos.mpr (Q_pos (by norm_num) _))

def adapted (p : C2) : Frame :=
  ⟨(gain p:ℂ),tilt p*(gain p:ℂ),((gain p:ℂ))⁻¹⟩

def back (p v : C2) : C2 :=
  ((gain p:ℂ)⁻¹*v.1,(gain p:ℂ)*(v.2-tilt p*v.1))

theorem tangent_back (p v : C2) : (adapted p).tangent (back p v)=v := by
  have hn : (gain p:ℂ)≠0 := by exact_mod_cast (gain_pos p).ne'
  rw [Frame.tangent_apply]
  apply Prod.ext <;> simp [adapted,back,hn]
  field_simp [hn]
  ring

theorem back_tangent (p v : C2) : back p ((adapted p).tangent v)=v := by
  have hn : (gain p:ℂ)≠0 := by exact_mod_cast (gain_pos p).ne'
  rw [Frame.tangent_apply]
  apply Prod.ext <;> simp [adapted,back,hn]
  field_simp [hn]
  ring

theorem adapted_det (p : C2) : (adapted p).base*(adapted p).fibre=1 := by
  have hn : (gain p:ℂ)≠0 := by exact_mod_cast (gain_pos p).ne'
  simp [adapted,hn]

def point (p q : C2) := p+(adapted p).tangent q
def pullForm (p : C2) (w : C2 → C2) (q : C2) := (adapted p).dual (w (point p q))
def relativeFrame (p y : C2) (l : Fin 2) := back p (frame y l)
def pulledInverse (p y : C2) := gram (frameWeight 1 y) (relativeFrame p y)

theorem point_at_zero (p : C2) : point p 0=p := by simp [point]

theorem point_derivative (p q : C2) :
    HasFDerivAt (point p) ((adapted p).tangent.restrictScalars ℝ) q :=
  ((adapted p).tangent.restrictScalars ℝ).hasFDerivAt.const_add p

theorem pull_derivative {p q : C2} {w : C2 → C2} (hw : DifferentiableAt ℝ w (point p q)) :
    fderiv ℝ (pullForm p w) q=(adapted p).jet (fderiv ℝ w (point p q)) :=
  (((adapted p).dual.restrictScalars ℝ).hasFDerivAt.comp q
    (hw.hasFDerivAt.comp q (point_derivative p q))).fderiv

theorem weights (p : C2) :
    frameWeight 1 p 0=(gain p)^2/2 ∧ frameWeight 1 p 1=2/(gain p)^2 := by
  have hq := Q_pos (by norm_num : (0:ℝ)<1) p
  have h := Real.sq_sqrt hq.le
  have hn := (CapMetric.weight_pos p.1).ne'
  constructor <;> simp [frameWeight,gain,div_pow,h] <;> field_simp [hn,hq.ne']

theorem normalized_center (p : C2) : pulledInverse p p=![![(1:ℂ)/2,0],![0,2]] := by
  have hn : (gain p:ℂ)≠0 := by exact_mod_cast (gain_pos p).ne'
  have e₀ : relativeFrame p p 0 = ((gain p:ℂ)⁻¹,0) := by
    change back p (horizontal p)=_; simp [back,tilt,horizontal]
  have e₁ : relativeFrame p p 1 = (0,(gain p:ℂ)) := by
    change back p alongFibre=_; simp [back,alongFibre]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [pulledInverse,gram,Fin.sum_univ_two,e₀,e₁,component,(weights p).1,(weights p).2] <;> field_simp [hn]

theorem inverse_as_gram (p : C2) :
    (fun i j => (Schauder.Bolt.unitInverse i j).val p)=gram (frameWeight 1 p) (frame p) :=
  funext fun i => funext fun j => inverse_frame (by norm_num) p i j

theorem rows_centered (p y : C2) (D : C2 →L[ℝ] C2) :
    hodgeRows (pulledInverse p y) ((adapted p).jet D)=
      hodgeRows (fun i j => (Schauder.Bolt.unitInverse i j).val y) D := by
  rw [inverse_as_gram]
  simpa only [pulledInverse,adapted_det,one_mul,Prod.mk.eta] using
    (adapted p).rows D (frameWeight 1 y) (frame y) (relativeFrame p y) (fun l => tangent_back p (frame y l))

end Ricci5.Kummer.CenteredCap
