import Ricci5.EguchiHansonTensorCurvature

/-! Covariant differentiation and the traced second covariant derivative
of endomorphisms in the orthonormal Eguchi--Hanson frame. -/
noncomputable section
open Matrix Set Filter Topology Function
namespace Ricci5.EguchiHanson.AngularForms
open PeriodForm LocalMetric

def frameDirection (a : ℝ) (x : Space4) (i : Fin 4) : Space4 :=
  (Matrix.of (adaptedForm a x))⁻¹ *ᵥ Pi.single i 1

theorem adapted_frameDirection {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (i : Fin 4) :
    Matrix.of (adaptedForm a x)*ᵥframeDirection a x i=Pi.single i 1 := by
  have detG := (metric_posDef ha hx).det_pos.ne'
  rw [adapted_metric ha hx,Matrix.det_mul,Matrix.det_transpose] at detG
  rw [frameDirection,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (mul_ne_zero_iff.mp detG).1),Matrix.one_mulVec]

theorem frameDirection_radial {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (i : Fin 4) :
    frameDirection a x i 0=(radialLength a (x 0))⁻¹*(Pi.single i (1:ℝ) : Space4) 0 := by
  have u := congrFun (adapted_frameDirection ha hx i) 0
  change (∑ j,radialLength a (x 0)*dx 0 j*frameDirection a x i j)=_ at u
  have eq (j : Fin 4) : dx 0 j=(Pi.single (0:Fin 4) (1:ℝ) : Space4) j := by simp [dx,Pi.single_apply,eq_comm]
  simp only [eq,mul_assoc,←Finset.mul_sum] at u
  change radialLength a (x 0)*((Pi.single (0:Fin 4) (1:ℝ) : Space4) ⬝ᵥ frameDirection a x i)=_ at u
  rw [single_dotProduct,one_mul] at u
  have hd : 0<discRoot a (x 0) := Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ hx.1 ha.le (by decide)))
  have hl : radialLength a (x 0)≠0 := (div_pos (sq_pos_of_pos (ha.trans hx.1)) hd).ne'
  rw [←u,←mul_assoc,inv_mul_cancel₀ hl,one_mul]

/-- The adapted Levi-Civita connection evaluated on its frame vectors. -/
def frameConnection (a r : ℝ) (i : Fin 4) : Mat4 :=
  Fin.cases 0 (fun n => rate a n r • generator n) i

theorem frameConnection_chart {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (i : Fin 4) :
    (∑ j,frameDirection a x i j • quaternionConnection (rateForm a) j x)=frameConnection a (x 0) i := by
  have pull (n : Fin 3) : (∑ j,frameDirection a x i j*(rate a n (x 0)*adaptedForm a x n.succ j))=
      rate a n (x 0)*(Pi.single i (1:ℝ) : Space4) n.succ := by
    have E := congrFun (adapted_frameDirection ha hx i) n.succ
    change (∑ j,adaptedForm a x n.succ j*frameDirection a x i j)=_ at E
    rw [←E,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have sum : (∑ j,frameDirection a x i j • quaternionConnection (rateForm a) j x)=
      ∑ n,(rate a n (x 0)*(Pi.single i (1:ℝ) : Space4) n.succ) • generator n := by
    simp only [quaternionConnection,quaternion_sum,Finset.smul_sum,smul_smul,rateForm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun n _ => by rw [←Finset.sum_smul,pull])
  rw [sum]
  refine Fin.cases ?_ (fun n => ?_) i
  · simp [frameConnection,Pi.single_apply]
  · simp [frameConnection,Pi.single_apply,Fin.succ_inj,Finset.sum_ite_eq',ite_smul]

/-- An endomorphism has one output index and one input index. -/
def frameNabla (a : ℝ) (K : Space4 → Mat4) (i : Fin 4) (x : Space4) : Mat4 :=
  Matrix.of (fun k l => (fderiv ℝ (fun y => K y k l) x) (frameDirection a x i))+frameConnection a (x 0) i*K x-K x*frameConnection a (x 0) i

/-- The subtracted term is differentiation along ∇_(eᵢ)eᵢ in the same frame. -/
def frameRoughLaplacian (a : ℝ) (K : Space4 → Mat4) (x : Space4) : Mat4 :=
  ∑ i,(frameNabla a (frameNabla a K i) i x-∑ j,(frameConnection a (x 0) i j i) • frameNabla a K j x)

theorem frameNabla_germ (a : ℝ) {K H : Space4 → Mat4} {x : Space4} (eqn : K=ᶠ[𝓝 x]H) (i : Fin 4) :
    frameNabla a K i x=frameNabla a H i x := by
  have der (k l : Fin 4) : fderiv ℝ (fun y => K y k l) x=fderiv ℝ (fun y => H y k l) x :=
    (show (fun y => K y k l)=ᶠ[𝓝 x](fun y => H y k l) by filter_upwards [eqn] with y hy; rw [hy]).fderiv_eq
  simp only [frameNabla,der,eqn.eq_of_nhds]

theorem frameNabla_radial {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a)
    {h : ℝ → ℝ} {v : ℝ} (dh : HasDerivAt h v (x 0)) (A : Mat4) (i : Fin 4) :
    frameNabla a (fun y => h (y 0) • A) i x =
      (v*((radialLength a (x 0))⁻¹*(Pi.single i (1:ℝ) : Space4) 0)) • A+
      h (x 0) • (frameConnection a (x 0) i*A-A*frameConnection a (x 0) i) := by
  have dc := dh.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : Fin 4 => ℝ) 0 x)
  have d (k l : Fin 4) : (fderiv ℝ (fun y : Space4 => (h (y 0) • A) k l) x) (frameDirection a x i)=
      (v*((radialLength a (x 0))⁻¹*(Pi.single i (1:ℝ) : Space4) 0))*A k l := by
    change (fderiv ℝ (fun y : Space4 => h (y 0)*A k l) x) _=_
    have vD := congrArg (fun D : Space4 →L[ℝ] ℝ => D (frameDirection a x i)) (dc.mul_const (A k l)).fderiv
    simp only [Function.comp_def] at vD
    refine vD.trans ?_
    simp [frameDirection_radial ha hx,ContinuousLinearMap.comp_apply]; ring
  unfold frameNabla
  simp only [d,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
  funext k l; simp [Matrix.of_apply]; ring

end Ricci5.EguchiHanson.AngularForms
