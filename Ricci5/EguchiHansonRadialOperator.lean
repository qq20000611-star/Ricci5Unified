import Ricci5.EguchiHansonRadialNabla

/-! Scalar reduction of the tensor Lichnerowicz operator on all three
radial modes, with the drift term computed from the angular accelerations. -/
noncomputable section
open Matrix Set Filter Topology Function
namespace Ricci5.EguchiHanson.AngularForms.RadialTest
open PeriodForm LocalMetric
variable {a r : ℝ} {x : Space4} {f f' : ℝ → ℝ} {u : ℝ}

def radialOperator (a r F G H : ℝ) :=
  (1-a^4/r^4)*H+(3/r+a^4/r^5)*G+(-8/r^2+24*a^4/r^6)*F

theorem reduction (ha : 0<a) (hr : a<r) (F G H : ℝ) :
    (H*speed a r^2+G*(2*a^4/r^5))+
      (F*radialRate a r^2*(-4)-(-radialRate a r)*(G*speed a r)+
       (F*radialRate a r^2*(-4)-(-radialRate a r)*(G*speed a r))+
       -((-longRate a r)*(G*speed a r)))+2*(F*(-2*(-2*radialEigenvalue a r)))=
        radialOperator a r F G H := by
  have p := (ha.trans hr).ne'
  have d := (disc_pos ha hr).ne'
  have t : (discRoot a r)^2=r^4-a^4 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hr.le 4))
  unfold radialOperator speed longRate radialRate radialEigenvalue middleRate radialLength
  rw [show a^4=r^4-(discRoot a r)^2 by linarith only [t]]
  field_simp [p,d]
  <;> ring

theorem lich (ha : 0<a) (hx : x∈chart a)
    (h : ∀ r, a<r → HasDerivAt f (f' r) r) (d : HasDerivAt f' u (x 0)) (v : Fin 3 → ℝ) :
    tensorLichnerowicz a (mode f v) x=
      radialOperator a (x 0) (f (x 0)) (f' (x 0)) u • modeMatrix v := by
  let r := x 0
  let K := mode f v
  let T := modeMatrix v
  have ax (n : Fin 3) : (∑ j,frameConnection a r n.succ j n.succ • frameNabla a K j x)=
      (-rate a n r) • ((f' r*speed a r) • T) := by
    rw [acceleration]
    exact congrArg ((-rate a n r) • ·) (radialNabla_zero ha hx (h _ hx.1) T)
  have rad : (∑ j,frameConnection a r 0 j 0 • frameNabla a K j x)=0 := by simp [frameConnection]
  have curv : curvatureAction a r (K x)=f r • ((-2*(-2*radialEigenvalue a r)) • T) := by
    have hom (t : ℝ) : curvatureAction a r (t • T)=t • curvatureAction a r T := by
      rw [curvatureAction_formula,curvatureAction_formula,Finset.smul_sum]
      exact Finset.sum_congr rfl (fun n _ => by rw [Matrix.mul_smul,Matrix.smul_mul,smul_comm])
    change curvatureAction a r (f r • T)=_
    rw [hom]
    simp only [T,modeMatrix,curvatureAction_mode,eigenvalue,if_true]
  change (∑ i,(frameNabla a (frameNabla a K i) i x-
    ∑ j,frameConnection a r i j i • frameNabla a K j x))+2 • curvatureAction a r (K x)=
      radialOperator a r (f r) (f' r) u • T
  rw [Fin.sum_univ_succ,Fin.sum_univ_three,rad,curv,← reduction ha hx.1]
  simp only [ax,sub_zero]
  simp only [K,radial ha hx h d,angular ha hx h,rate,
    show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,if_false,if_true,smul_zero,zero_sub]
  dsimp only [T,r]
  module

end Ricci5.EguchiHanson.AngularForms.RadialTest
