import Ricci5.KummerPhysicalVanishing
import Ricci5.KummerPhysicalRowScaling

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The cap, double cover and flat exterior equations are homogeneous
for the same real scalar on the original global one-form. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm

structure Geometry where
  scale : BackgroundScale
  energy : Energy
  cap : Tip → Bool → R → Mat
  cone : Tip → R → Mat
  flat : R → Mat

def atWeight (D : Geometry) (ν : ℝ) (u : OneForm) (M : ℝ) :=
  SizeBound D.scale ν D.energy u M

structure Equations (D : Geometry) (u f : OneForm) : Prop where
  cap : CapEquation D.energy u f D.cap
  cone : ConeEquation D.energy u f D.cone
  exterior : ExteriorEquation D.scale D.energy u f D.flat

variable {D : Geometry} {u f : OneForm} {t ν M : ℝ}

theorem rough_smul (m : R → Mat) (b : R → R) (a : ℝ) (x : R) :
    roughOne m (a • b) x = a • roughOne m b x := by
  have g : Dilation.metric 0 1 m = m := by
    funext z
    simp [Dilation.metric,Dilation.coord]
  have w : Dilation.form 0 1 b a = a • b := by
    funext z j
    simp [Dilation.form,Dilation.coord]
  funext j
  simpa only [g,w,Dilation.coord,one_smul,zero_add,one_pow,mul_one,Pi.smul_apply,
    smul_eq_mul] using Dilation.rough 0 1 m b a x j

theorem coeff_smul (a : ℝ) (v : C2) : coeff (a • v) = a • coeff v := by
  funext j
  fin_cases j <;> simp [coeff,Complex.real_smul]

theorem original_smul (a : ℝ) (w : OneForm) (b : Tip) (i : Bool) :
    CapBlowup.original (a • w) b i = a • CapBlowup.original w b i := by
  funext x
  simp only [CapBlowup.original,asReal,representative_smul,coeff_smul,Pi.smul_apply]

theorem lifted_smul (a : ℝ) (w : OneForm) (b : Tip) :
    lifted (a • w) b = a • lifted w b := by
  funext x
  simp only [lifted,inLift_real_smul,coeff_smul,Pi.smul_apply]

theorem cover_smul (a : ℝ) (w : OneForm) : onCover (a • w) = a • onCover w := by
  funext x
  simp only [onCover,onTorus,torusCoeffs,representative_smul,coeff_smul,Pi.smul_apply]

theorem Equations.smul (h : Equations D u f) (a : ℝ) :
    Equations D (a • u) (a • f) := by
  refine ⟨⟨h.cap.metric,?_⟩,⟨h.cone.metric,?_⟩,⟨h.exterior.metric,?_⟩⟩
  · intro b i q
    rw [original_smul,rough_smul,h.cap.equation,original_smul,Pi.smul_apply]
  · intro b x hp hr
    rw [lifted_smul,rough_smul,h.cone.equation _ _ hp hr,lifted_smul,Pi.smul_apply]
  · intro x reg ext
    rw [cover_smul,rough_smul,h.exterior.equation _ reg ext,cover_smul,Pi.smul_apply]

end Physical
end Ricci5.Kummer.Concentration
