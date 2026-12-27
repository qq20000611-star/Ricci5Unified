import Ricci5.EguchiHansonPeriodRigidity
import Ricci5.EguchiHansonPeriodMass

/-! Right quaternion multiplication in the oriented orthonormal frame.
Changing the first angular coframe sign gives the duality convention
used for the cylinder. -/
noncomputable section
open Set Matrix
open scoped Quaternion InnerProductSpace
namespace Ricci5.EguchiHanson.Link
open PeriodForm Ricci5.PeriodMoments.QuaternionFrame

def quaternionForm (a : ℝ) (x : Space4) (q : ℍ) : Two := fun i j =>
  ∑ k, ∑ l, ⟪frame k*q,frame l⟫_ℝ *
    orientedCoframe a x k i*orientedCoframe a x l j

set_option maxHeartbeats 1200000 in
theorem quaternionForm_eq (a : ℝ) (x : Space4) {q : ℍ} (hq : q.re=0) :
    quaternionForm a x q=summand a x (-q.imI) q.imJ q.imK := by
  funext i j
  simp only [quaternionForm,Fin.sum_univ_four,Quaternion.inner_def]
  simp (config:={decide:=true}) [frame,orientedCoframe,summand,wedge,Quaternion.re_mul,hq]
  ring

private theorem radial_rows (a v X Y Z : ℝ) (x : Space4) :
    let w := fun i => Real.sqrt (weights a x i)
    rpull v (summand a x X Y Z)=
      ![v*w 0*w 1*X,v*w 0*w 2*Y+Real.cos (x 1)*(v*w 0*w 3*Z),v*w 0*w 3*Z] := by
  ext i
  fin_cases i <;> simp (config:={decide:=true}) [rpull,summand,wedge,orthCoframe,coframe,
    transvection,Matrix.single] <;> ring

theorem radial_injective {a v : ℝ} {x : Space4} (ha : 0<a) (m : x∈chart a) (hv : 0<v)
    {q p : ℍ} (hq : q.re=0) (hp : p.re=0)
    (e : rpull v (quaternionForm a x q)=rpull v (quaternionForm a x p)) : q=p := by
  rw [quaternionForm_eq a x hq,quaternionForm_eq a x hp,radial_rows,radial_rows] at e
  have hf := profile_pos ha m.1
  have hr := ha.trans m.1
  have ht := Real.sin_pos_of_mem_Ioo m.2
  let w := fun i => Real.sqrt (weights a x i)
  have pos (i : Fin 4) : 0<w i := by fin_cases i <;> simp [w,weights,angular] <;> positivity
  have nz (i : Fin 4) : v*w 0*w i≠0 :=
    mul_ne_zero (mul_ne_zero hv.ne' (pos 0).ne') (pos _).ne'
  have l : -q.imI= -p.imI := mul_left_cancel₀ (nz 1) (congrFun e 0)
  have n : q.imK=p.imK := mul_left_cancel₀ (nz 3) (congrFun e 2)
  have mid : v*w 0*w 2*q.imJ+Real.cos (x 1)*(v*w 0*w 3*q.imK)=
      v*w 0*w 2*p.imJ+Real.cos (x 1)*(v*w 0*w 3*p.imK) := congrFun e 1
  rw [n] at mid
  have y : q.imJ=p.imJ := mul_left_cancel₀ (nz 2) (add_right_cancel mid)
  ext <;> simp [hq,hp,neg_inj.mp l,y,n]

theorem radial_model (a : ℝ) {x : Space4} (ha : 0<a) (m : x∈chart a) (v c : ℝ) :
    rpull v (quaternionForm a x (c • periodQuaternion a (x 0)))=
      c • rpull v (exteriorDerivative a x) := by
  have e (i j) : quaternionForm a x (c • periodQuaternion a (x 0)) i j=c*exteriorDerivative a x i j := by
    rw [exteriorDerivative_quaternion ha m]
    simp only [quaternionForm,Algebra.mul_smul_comm,real_inner_smul_left,Finset.mul_sum,mul_assoc]
  ext i
  fin_cases i <;> simp [rpull,e] <;> ring

end Ricci5.EguchiHanson.Link
