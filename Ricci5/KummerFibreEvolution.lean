import Ricci5.KummerKahlerBackground
import Ricci5.KummerExceptionalPeriod

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A shrinking exceptional curve cannot be obtained by letting the scale in
this static family vary with time in the uncoupled fibre Kähler–Ricci equation.
The assertion uses just one component of that equation at the bolt. -/
noncomputable section
open Set Function
open scoped Manifold
namespace Ricci5.Kummer
open CapMetric CanonicalForm

def BackgroundScale.capLogDet (P : BackgroundScale) (p : C2) :=
  Real.log (backgroundMatrix P.a P.S p).determinant

theorem BackgroundScale.logDet_bolt (P : BackgroundScale) (s : ℂ) :
    P.capLogDet (s,0)=Real.log (1/4 : ℝ) := by
  rw [capLogDet,background_determinant P.ha P.hS,(bolt_values P.a P.hS s).2]

theorem BackgroundScale.tangent_Levi_logDet (P : BackgroundScale) (s v : ℂ) :
    lineLevi P.capLogDet (s,0) (v,0)=0 := by
  have he (w : ℂ) : (fun t : ℝ => P.capLogDet ((s,0)+t • ((w,0):C2)))=fun _ => Real.log (1/4:ℝ) := by
    funext t
    change P.capLogDet (s+t • w,0+t • (0:ℂ))=_
    rw [smul_zero,add_zero,P.logDet_bolt]
  unfold lineLevi
  rw [show Complex.I • ((v,0):C2)=(Complex.I*v,0) by ext <;> simp [smul_eq_mul],he,he]
  simp

/-- The speed factor accommodates the common time and Ricci sign conventions. -/
theorem scale_constant_of_fibre_equation (P : ℝ → BackgroundScale) (T : ℝ) (b : Tip) (speed : ℝ → ℝ)
    (heq : ∀ t∈Ioo 0 T,
      HasDerivAt (fun q => (P q).energy (exceptionalLine b false 0)
        (mfderiv 𝓘(ℂ) complexModel (exceptionalLine b false) 0 (1:ℂ)))
        (speed t*lineLevi (P t).capLogDet (0,0) (1,0)) t)
    {u v : ℝ} (hu : u∈Ioo 0 T) (hv : v∈Ioo 0 T) : (P u).a=(P v).a := by
  have hd (t : ℝ) (ht : t∈Ioo 0 T) : HasDerivAt (fun q => (P q).a^2) 0 t := by
    simpa only [exceptionalLine_length,CapMetric.weight,map_zero,add_zero,one_pow,div_one,map_one,mul_one,
      BackgroundScale.tangent_Levi_logDet,mul_zero] using heq t ht
  have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hd t ht).deriv) hu hv
  exact (sq_eq_sq₀ (P u).ha.le (P v).ha.le).mp h

end Ricci5.Kummer
