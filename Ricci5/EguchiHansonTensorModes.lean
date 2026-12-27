import Ricci5.EguchiHansonFrameLaplacian

/-! Radial traceless tensor modes on the regular Eguchi--Hanson cap.
The curvature and rough terms come from the same Levi-Civita connection. -/
noncomputable section
open Matrix Set Filter Topology Function
namespace Ricci5.EguchiHanson.AngularForms
open PeriodForm LocalMetric

def matrixBracket (A B : Mat4) := A*B-B*A

def modeMatrix (v : Fin 3 → ℝ) := rightQuaternion v*generator 2

def modeAmplitude (a r : ℝ) := a^2/r^4

def tensorMode (a : ℝ) (v : Fin 3 → ℝ) (x : Space4) : Mat4 := modeAmplitude a (x 0) • modeMatrix v

theorem modeAmplitude_deriv {a r : ℝ} (hr : 0<r) :
    HasDerivAt (modeAmplitude a) (-4*modeAmplitude a r/r) r := by
  have h := (hasDerivAt_const r (a^2)).div ((hasDerivAt_id r).pow 4) (pow_ne_zero _ hr.ne')
  apply h.congr_deriv
  dsimp [modeAmplitude]; field_simp [hr.ne']; ring

theorem radialNabla_zero {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a)
    {h : ℝ → ℝ} {v : ℝ} (dh : HasDerivAt h v (x 0)) (A : Mat4) :
    frameNabla a (fun y => h (y 0) • A) 0 x=(v*(radialLength a (x 0))⁻¹) • A := by
  rw [frameNabla_radial ha hx dh]; simp [frameConnection]

theorem radialNabla_succ {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a)
    {h : ℝ → ℝ} {v : ℝ} (dh : HasDerivAt h v (x 0)) (A : Mat4) (n : Fin 3) :
    frameNabla a (fun y => h (y 0) • A) n.succ x=
      (h (x 0)*rate a n (x 0)) • matrixBracket (generator n) A := by
  rw [frameNabla_radial ha hx dh]
  simp [frameConnection,matrixBracket,Matrix.smul_mul,Matrix.mul_smul,←smul_sub,smul_smul]

theorem tensorMode_nabla_zero {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (v : Fin 3 → ℝ) :
    frameNabla a (tensorMode a v) 0 x=(-4*radialRate a (x 0)*modeAmplitude a (x 0)) • modeMatrix v := by
  change frameNabla a (fun y => modeAmplitude a (y 0) • modeMatrix v) 0 x=_
  rw [radialNabla_zero ha hx (modeAmplitude_deriv (ha.trans hx.1))]
  congr 1
  dsimp [radialLength,radialRate]; field_simp [(ha.trans hx.1).ne',(disc_pos ha hx.1).ne'] <;> ring

theorem tensorMode_nabla_succ {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (v : Fin 3 → ℝ) (n : Fin 3) :
    frameNabla a (tensorMode a v) n.succ x=(modeAmplitude a (x 0)*rate a n (x 0)) • matrixBracket (generator n) (modeMatrix v) :=
  radialNabla_succ ha hx (modeAmplitude_deriv (ha.trans hx.1)) _ n

theorem mode_sandwich (v : Fin 3 → ℝ) (n : Fin 3) :
    generator n*modeMatrix v*generator n=if n=2 then -modeMatrix v else modeMatrix v := by
  unfold modeMatrix
  rw [←Matrix.mul_assoc (generator n),show generator n*rightQuaternion v=rightQuaternion v*generator n from right_commutes _ _]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (generator n),generator_sandwich]
  split_ifs <;> simp

theorem mode_doubleBracket (v : Fin 3 → ℝ) (n : Fin 3) :
    matrixBracket (generator n) (matrixBracket (generator n) (modeMatrix v))=
      if n=2 then 0 else (-4:ℝ) • modeMatrix v := by
  have formula (A B : Mat4) : matrixBracket A (matrixBracket A B)=
      (A*A)*B+B*(A*A)-(A*B*A+A*B*A) := by unfold matrixBracket; noncomm_ring
  rw [formula,generator_square,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_neg,Matrix.mul_one,mode_sandwich]
  split_ifs <;> module

theorem generator_vertical_column (n : Fin 3) (j : Fin 4) :
    generator n j n.succ= -(Pi.single (0:Fin 4) (1:ℝ) : Space4) j := by
  fin_cases n <;> fin_cases j <;> norm_num [generator,quaternionMatrix,Pi.single_apply,Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]

private theorem frame_acceleration (a r : ℝ) (n : Fin 3) (D : Fin 4 → Mat4) :
    (∑ j,frameConnection a r n.succ j n.succ • D j)=(-rate a n r) • D 0 := by
  simp only [frameConnection,Fin.cases_succ,Matrix.smul_apply,smul_eq_mul,generator_vertical_column]
  rw [Finset.sum_eq_single (0:Fin 4)]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem tensorMode_second_angular {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a)
    (v : Fin 3 → ℝ) (n : Fin 3) :
    frameNabla a (frameNabla a (tensorMode a v) n.succ) n.succ x=
    (modeAmplitude a (x 0)*(rate a n (x 0))^2) •
      (if n=2 then 0 else (-4:ℝ) • modeMatrix v) := by
  have eqn : frameNabla a (tensorMode a v) n.succ=ᶠ[𝓝 x]
      (fun y => (modeAmplitude a (y 0)*rate a n (y 0)) • matrixBracket (generator n) (modeMatrix v)) := by
    filter_upwards [(isOpen_chart a).mem_nhds hx] with y hy; exact tensorMode_nabla_succ ha hy v n
  have d := (modeAmplitude_deriv (a:=a) (ha.trans hx.1)).mul (rate_derivative ha hx.1 n)
  have e := radialNabla_succ ha hx d (matrixBracket (generator n) (modeMatrix v)) n
  simp only [Pi.mul_apply] at e
  rw [frameNabla_germ a eqn,e,mode_doubleBracket]
  congr 1; ring

private theorem radialRate_deriv {a r : ℝ} (ha : 0<a) (hr : a<r) :
    HasDerivAt (radialRate a) ((radialEigenvalue a r-(radialRate a r)^2)*radialLength a r) r := by
  have he : rate a (0 : Fin 3)=radialRate a := by funext x; simp [rate]
  simpa [he,eigenvalue] using rate_derivative ha hr 0

theorem tensorMode_second_radial {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (v : Fin 3 → ℝ) :
    frameNabla a (frameNabla a (tensorMode a v) 0) 0 x=
      ((-4*radialEigenvalue a (x 0)+20*(radialRate a (x 0))^2)*modeAmplitude a (x 0)) • modeMatrix v := by
  have eqn : frameNabla a (tensorMode a v) 0=ᶠ[𝓝 x]
      (fun y => (-4*radialRate a (y 0)*modeAmplitude a (y 0)) • modeMatrix v) := by
    filter_upwards [(isOpen_chart a).mem_nhds hx] with y hy; exact tensorMode_nabla_zero ha hy v
  have d := ((radialRate_deriv ha hx.1).const_mul (-4)).mul (modeAmplitude_deriv (a:=a) (ha.trans hx.1))
  have e := radialNabla_zero ha hx d (modeMatrix v)
  simp only [Pi.mul_apply] at e
  rw [frameNabla_germ a eqn,e]
  congr 1; dsimp [radialRate,radialLength]; field_simp [(ha.trans hx.1).ne',(disc_pos ha hx.1).ne']; ring

private theorem rates_product {a r : ℝ} (ha : 0<a) (hr : a<r) :
    radialRate a r*longRate a r=(radialRate a r)^2+radialEigenvalue a r := by
  have hd := (disc_pos ha hr).ne'
  have h := Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hr.le 4))
  change (discRoot a r)^2=r^4-a^4 at h
  have swap : a^4=r^4-(discRoot a r)^2 := by linarith only [h]
  dsimp [longRate,middleRate,radialRate,radialEigenvalue]; rw [swap]
  field_simp [hd,(ha.trans hr).ne']; ring

theorem tensorMode_rough {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (v : Fin 3 → ℝ) :
    frameRoughLaplacian a (tensorMode a v) x=(-8*radialEigenvalue a (x 0)) • tensorMode a v x := by
  let r := x 0
  let K := tensorMode a v
  let T := modeMatrix v
  let h := modeAmplitude a r
  let k := radialRate a r
  let l := longRate a r
  let q := radialEigenvalue a r
  have ax (n : Fin 3) : (∑ j,frameConnection a r n.succ j n.succ • frameNabla a K j x)=
      (-rate a n r) • ((-4*k*h) • T) := by
    rw [frame_acceleration,show frameNabla a K 0 x=_ from tensorMode_nabla_zero ha hx v]
  have ang (n : Fin 3) : frameNabla a (frameNabla a K n.succ) n.succ x=
      (h*(rate a n r)^2) • (if n=2 then 0 else (-4:ℝ) • T) := tensorMode_second_angular ha hx v n
  have rr : frameNabla a (frameNabla a K 0) 0 x=((-4*q+20*k^2)*h) • T := tensorMode_second_radial ha hx v
  have rad : (∑ j,frameConnection a r 0 j 0 • frameNabla a K j x)=0 := by simp [frameConnection]
  have rel : k*l=k^2+q := rates_product ha hx.1
  change (∑ i,(frameNabla a (frameNabla a K i) i x-∑ j,frameConnection a r i j i • frameNabla a K j x))=
    (-8*q) • (h • T)
  rw [Fin.sum_univ_succ,Fin.sum_univ_three,rad,rr]
  simp only [ax,ang,sub_zero]
  simp only [rate,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,if_false,if_true,smul_zero,
    zero_sub,smul_smul]
  have scal : (-4*q+20*k^2)*h+((h*k^2*(-4)-(-k)*(-4*k*h))+
      (h*k^2*(-4)-(-k)*(-4*k*h))+-((-l)*(-4*k*h)))=(-8*q)*h := by
    linear_combination -4*h*rel
  funext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul]
  dsimp only [k,l] at scal ⊢
  linear_combination (T i j)*scal

def tensorLichnerowicz (a : ℝ) (K : Space4 → Mat4) (x : Space4) : Mat4 :=
  frameRoughLaplacian a K x+2 • curvatureAction a (x 0) (K x)

theorem tensorMode_kernel {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (v : Fin 3 → ℝ) :
    tensorLichnerowicz a (tensorMode a v) x=0 := by
  rw [tensorLichnerowicz,tensorMode_rough ha hx]
  have hom (t : ℝ) (A : Mat4) : curvatureAction a (x 0) (t • A)=t • curvatureAction a (x 0) A := by
    rw [curvatureAction_formula,curvatureAction_formula,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun n _ => by rw [Matrix.mul_smul,Matrix.smul_mul,smul_comm])
  simp only [tensorMode,modeMatrix,hom,curvatureAction_mode,eigenvalue,eq_self,if_true,smul_smul]
  module

theorem modeMatrix_symmetric_tracefree (v : Fin 3 → ℝ) :
    (modeMatrix v).transpose=modeMatrix v ∧ (modeMatrix v).trace=0 := by
  constructor
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [modeMatrix,rightQuaternion,generator,quaternionMatrix,Matrix.mul_apply,
      Matrix.transpose_apply,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring
  · simp [Matrix.trace,Matrix.diag,Fin.sum_univ_four,modeMatrix,rightQuaternion,generator,quaternionMatrix,
      Matrix.mul_apply,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring

theorem tensorMode_symmetric_tracefree (a : ℝ) (v : Fin 3 → ℝ) (x : Space4) :
    (tensorMode a v x).transpose=tensorMode a v x ∧ (tensorMode a v x).trace=0 := by
  obtain ⟨hs,ht⟩ := modeMatrix_symmetric_tracefree v
  simp [tensorMode,Matrix.transpose_smul,Matrix.trace_smul,hs,ht]

def frameDivergence (a : ℝ) (K : Space4 → Mat4) (x : Space4) : Space4 :=
  ∑ i,frameNabla a K i x*ᵥPi.single i 1

private theorem bracket_on_direction (v : Fin 3 → ℝ) (n : Fin 3) :
    matrixBracket (generator n) (modeMatrix v)*ᵥPi.single n.succ 1=
      if n=2 then 0 else (2:ℝ) • (modeMatrix v*ᵥPi.single 0 1) := by
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one]
  funext j
  fin_cases n <;> fin_cases j <;> simp [matrixBracket,modeMatrix,generator,quaternionMatrix,rightQuaternion,
    Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons] <;> ring

theorem tensorMode_divergence_free {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (v : Fin 3 → ℝ) :
    frameDivergence a (tensorMode a v) x=0 := by
  rw [frameDivergence,Fin.sum_univ_succ,Fin.sum_univ_three,tensorMode_nabla_zero ha hx]
  simp only [tensorMode_nabla_succ ha hx,Matrix.smul_mulVec,bracket_on_direction,rate,
    show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,if_false,eq_self,if_true,smul_zero,add_zero,smul_smul]
  module

theorem tensorMode_injective {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) :
    Function.Injective (fun v => tensorMode a v x) := by
  intro u v huv
  have pos : 0<modeAmplitude a (x 0) := div_pos (sq_pos_of_pos ha) (pow_pos (ha.trans hx.1) 4)
  have mats : modeMatrix u=modeMatrix v := by
    funext i j
    exact mul_left_cancel₀ pos.ne' (congrArg (fun A : Mat4 => A i j) huv)
  have right := congrArg (fun A : Mat4 => A*generator 2) mats
  simp only [modeMatrix,Matrix.mul_assoc,generator_square,Matrix.mul_neg,Matrix.mul_one,neg_inj] at right
  funext j
  have entry := congrArg (fun A : Mat4 => A j.succ 0) right
  fin_cases j <;> exact entry

end Ricci5.EguchiHanson.AngularForms
