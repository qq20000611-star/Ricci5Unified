import Ricci5.EguchiHansonEulerAffineMetric
import Ricci5.KummerWedgeCoordinates

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Jacobian from the ordered Euler axes to the two oriented complex axes. The order of the two angle columns determines the sign. -/
noncomputable section
open Set Function Matrix Filter Topology
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric EguchiHanson EguchiHanson.AngularForms RealCoordinates Forms
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false


def eulerAxes (a : ℝ) (x : Space4) (j : Fin 4) :=
  eulerTangent a x (Pi.single j 1)

theorem sparse_det (a b c d e f g h i j k l : ℝ) :
    (!![0,a,b,0; 0,c,d,0; e,f,g,h; i,j,k,l] : Matrix (Fin 4) (Fin 4) ℝ).det =
      (a*d-b*c)*(e*l-h*i) := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.ext_iff]
  ring

def axisMatrix (u v d w h : ℝ) (P Q : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,P.re*u,P.im*v,0;
     0,P.im*u,-P.re*v,0;
     Q.re*d,-Q.re*w,-Q.im*h,-Q.im*h;
     Q.im*d,-Q.im*w,Q.re*h,Q.re*h]

theorem axisMatrix_det (u v d w h : ℝ) (P Q : ℂ) (hp : Complex.normSq P = 1)
    (hq : Complex.normSq Q = 1) :
    (axisMatrix u v d w h P Q).det = -(u*v*d*h) := by
  rw [axisMatrix, sparse_det]
  rw [Complex.normSq_apply] at hp hq
  have e : P.re*u*(-P.re*v)-P.im*v*(P.im*u) = -(u*v) := by
    linear_combination -u*v*hp
  have f : Q.re*d*(Q.re*h)- -Q.im*h*(Q.im*d) = d*h := by
    linear_combination d*h*hq
  rw [e,f]
  ring

theorem euler_matrix (a : ℝ) (x : Space4) :
    let c := Real.cos (x 1/2)
    let s := Real.sin (x 1/2)
    let d := discRoot a (x 0)
    tangentBasis.toMatrix (eulerAxes a x) =
      axisMatrix (1/(2*c^2)) (s/c) (2*(x 0)^3/d*c^2) (d*c*s) (d*c^2)
        (phase (-x 2)) (phase (x 3+x 2)) := by
  intro c s d
  ext i j
  rw [Module.Basis.toMatrix_apply, tangentBasis, Module.Basis.map_repr,
    LinearEquiv.trans_apply, Pi.basisFun_repr]
  change components (eulerAxes a x j) i = _
  rw [components_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [eulerAxes,eulerTangent,axisMatrix,
      Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] <;>
    simp [c,s,d]

theorem euler_det {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ EguchiHanson.chart a) :
    tangentBasis.det (eulerAxes a x) = -((x 0)^3 * Real.sin (x 1) / 2) := by
  rw [Module.Basis.det_apply, euler_matrix, axisMatrix_det _ _ _ _ _ _ _ (phase_unit _) (phase_unit _)]
  have hd := disc_pos ha hx.1
  have hc := half_cos_pos hx
  have hs := Real.sin_two_mul (x 1/2)
  rw [show 2*(x 1/2)=x 1 by ring] at hs
  rw [hs]
  field_simp


end Ricci5.Kummer.EHBolt
