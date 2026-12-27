import Ricci5.EguchiHansonEulerAffineMetric
import Ricci5.EguchiHansonTensorModes

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The third transverse-traceless Euler mode is exactly the derivative
of the smooth bolt metric with respect to its area parameter. -/
noncomputable section
open Set Filter Topology Function Matrix
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric EguchiHanson EguchiHanson.AngularForms LocalMetric

def areaDirection : Fin 3 → ℝ := Pi.single 2 1

theorem area_mode_components (V : Space4) :
    V ⬝ᵥ (modeMatrix areaDirection *ᵥ V)=(V 1)^2+(V 2)^2-((V 0)^2+(V 3)^2) := by
  simp [dotProduct,mulVec,Fin.sum_univ_four,modeMatrix,Matrix.mul_apply,areaDirection,
    rightQuaternion,generator,quaternionMatrix,Pi.single_apply,Fin.ext_iff,cons_val_two,cons_val_three,head_cons,tail_cons]
  ring

theorem coframe_values (a : ℝ) (x v : Space4) :
    adaptedForm a x *ᵥ v= ![radialLength a (x 0)*v 0,
      (x 0)/2*(Real.cos (x 3)*v 1+Real.sin (x 3)*Real.sin (x 1)*v 2),
      (x 0)/2*(-Real.sin (x 3)*v 1+Real.cos (x 3)*Real.sin (x 1)*v 2),
      angularLength a (x 0) 2*(v 3+Real.cos (x 1)*v 2)] := by
  funext i
  have zero (j : Fin 4) := adaptedForm_zero a x j
  have one (j : Fin 4) : adaptedForm a x 1 j=angularLength a (x 0) 0*link x 0 j := rfl
  have two (j : Fin 4) : adaptedForm a x 2 j=angularLength a (x 0) 1*link x 1 j := rfl
  have three (j : Fin 4) : adaptedForm a x 3 j=angularLength a (x 0) 2*link x 2 j := rfl
  fin_cases i <;> first | change (adaptedForm a x *ᵥ v) 0=_ | change (adaptedForm a x *ᵥ v) 1=_ | change (adaptedForm a x *ᵥ v) 2=_ | change (adaptedForm a x *ᵥ v) 3=_
  all_goals simp only [mulVec,dotProduct,Fin.sum_univ_four,zero,one,two,three] <;>
    norm_num [zero,one,two,three,link,dx,angularLength,Pi.single_apply,Fin.ext_iff,
      cons_val_two,cons_val_three,head_cons,tail_cons] <;> ring

theorem area_mode_coframe (a : ℝ) (x v : Space4) :
    let V := adaptedForm a x *ᵥ v
    V ⬝ᵥ (modeMatrix areaDirection *ᵥ V)=sphereSquare x v-fibreSquareEuler a x v := by
  dsimp only
  rw [area_mode_components,coframe_values]
  simp only [cons_val_zero,cons_val_one,cons_val_two,cons_val_three,head_cons,tail_cons]
  unfold sphereSquare fibreSquareEuler
  linear_combination (x 0)^2/4*((v 1)^2+(Real.sin (x 1)*v 2)^2)*(Real.sin_sq_add_cos_sq (x 3))

theorem area_variation_is_kernel_mode {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈EguchiHanson.chart a) (v : Space4) :
    let V := adaptedForm a x *ᵥ v
    variation (a^2) (eulerPoint a x) (eulerTangent a x v)=V ⬝ᵥ (tensorMode a areaDirection x *ᵥ V) := by
  dsimp only
  rw [scaleMode_euler_pullback ha hx,tensorMode,Matrix.smul_mulVec,dotProduct_smul,area_mode_coframe]
  rfl

end Ricci5.Kummer.EHBolt
