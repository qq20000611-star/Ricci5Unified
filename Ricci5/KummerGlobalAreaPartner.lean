import Ricci5.KummerWeakScalarInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The scalar reconstruction in Kähler coordinates uses the global holomorphic
area form. Its coefficient is one in a torus frame and has absolute value
one half in a bolt frame. Contracting it with the metric dual produces one
global complex covector on the resolved surface. -/
noncomputable section
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric FibreWeight HodgeAffine Wirtinger MetricRigidity

private def row (P : BackgroundScale) (i : ChartIndex) (p u : C2) (j : Fin 2) : ℂ :=
  (chartInverse P i 0 j).val p*u.1+(chartInverse P i 1 j).val p*u.2

def sharpCoords (P : BackgroundScale) (i : ChartIndex) (p u : C2) : C2 :=
  (2*star (row P i p u 0),2*star (row P i p u 1))

theorem sharpCoords_pair (P : BackgroundScale) (i : ChartIndex) (p u w : C2) :
    matrixPair (P.chartMatrix i p) (sharpCoords P i p u) w=covPair u w := by
  have eqn (j k : Fin 2) := congrFun (congrFun (chartInverse_metric P i p) j) k
  have e₀ := eqn 0 0
  have e₁ := eqn 0 1
  have e₂ := eqn 1 0
  have e₃ := eqn 1 1
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Form.matrix,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at e₀ e₁ e₂ e₃
  norm_num at e₀ e₁ e₂ e₃
  simp only [matrixPair,sharpCoords,row,covPair,star_mul,Complex.star_def,Complex.conj_conj,map_ofNat]
  linear_combination 2*u.1*w.1*e₀ + 2*u.1*w.2*e₁ + 2*u.2*w.1*e₂ + 2*u.2*w.2*e₃

private def inFrame {y : Resolved} (F : SurfaceFrame y) (P : BackgroundScale) (u : OneForm) :=
  F.components.symm (sharpCoords P F.index F.parameter (chartCoeffs F (u y)))

theorem inFrame_represents {y : Resolved} (F : SurfaceFrame y) (P : BackgroundScale)
    (h : y∈F.index.active P.S) (u : OneForm) (v : SurfaceTangent y) :
    P.metric y (inFrame F P u) v=u y v := by
  rcases F with ⟨i,p,rfl⟩
  let F := i.atParam p
  change P.metric (i.param p) (F.components.symm (sharpCoords P i p (chartCoeffs F (u _)))) v=_
  have e := P.matrix_represents_metric i p h (sharpCoords P i p (chartCoeffs F (u _))) (F.components v)
  rw [sharpCoords_pair,chart_eval] at e
  simpa [F] using e.symm

private theorem repr_unique (P : BackgroundScale) {y : Resolved} {v w : SurfaceTangent y}
    (eqn : ∀ z, P.metric y v z=P.metric y w z) : v=w := by
  have h (z : SurfaceTangent y) : P.metric y z v=P.metric y z w := by
    rw [←(P.metric_hermitian y v z z 1).2.2,←(P.metric_hermitian y w z z 1).2.2,eqn]
  by_contra hn
  have hv := P.metric_positive y (sub_ne_zero.mpr hn)
  have el (z : SurfaceTangent y) : P.metric y z (v-w)=0 := by
    rw [sub_eq_add_neg,←neg_one_smul ℂ w,(P.metric_hermitian y z v ((-1:ℂ) • w) 1).1,
      (P.metric_hermitian y z w v (-1)).2.1,h]
    ring
  rw [el] at hv
  exact lt_irrefl _ hv

def sharp (P : BackgroundScale) (u : OneForm) (y : Resolved) : SurfaceTangent y :=
  inFrame (P.frame y) P u

theorem sharp_represents (P : BackgroundScale) (u : OneForm) (y : Resolved) (v : SurfaceTangent y) :
    P.metric y (sharp P u y) v=u y v := inFrame_represents (P.frame y) P (P.frame_active y) u v

theorem sharp_in_frame {y : Resolved} (F : SurfaceFrame y) (P : BackgroundScale)
    (h : y∈F.index.active P.S) (u : OneForm) :
    F.components (sharp P u y)=sharpCoords P F.index F.parameter (chartCoeffs F (u y)) := by
  have e : sharp P u y=inFrame F P u := repr_unique P
    (fun z => (sharp_represents P u y z).trans (inFrame_represents F P h u z).symm)
  rw [e,inFrame,ContinuousLinearEquiv.apply_symm_apply]

/-- One half of the contraction of the globally defined (2,0) form by
the Hermitian dual of a (1,0) covector. -/
def areaPartner (P : BackgroundScale) (u : OneForm) : OneForm := fun y =>
  let F := P.frame y
  let v := F.components (sharp P u y)
  ((1/2:ℂ)*F.index.areaCoefficient) •
    ((covMap (-v.2,v.1)).comp F.components.toContinuousLinearMap)

theorem areaPartner_apply (P : BackgroundScale) (u : OneForm) (y : Resolved) (v : SurfaceTangent y) :
    areaPartner P u y v=(1/2:ℂ)*surfaceArea y (sharp P u y) v := by
  rw [surfaceArea_in_frame (P.frame y),ChartIndex.area_formula]
  change ((1/2:ℂ)*(P.frame y).index.areaCoefficient)*covPair
    (-((P.frame y).components (sharp P u y)).2,((P.frame y).components (sharp P u y)).1)
    ((P.frame y).components v)=_
  simp only [covPair,area]
  ring

def partnerCoords (P : BackgroundScale) (i : ChartIndex) (p u : C2) : C2 :=
  (-i.areaCoefficient*star (row P i p u 1),i.areaCoefficient*star (row P i p u 0))

theorem areaPartner_in_frame {y : Resolved} (F : SurfaceFrame y) (P : BackgroundScale)
    (h : y∈F.index.active P.S) (u : OneForm) :
    chartCoeffs F (areaPartner P u y)=partnerCoords P F.index F.parameter (chartCoeffs F (u y)) := by
  apply Prod.ext
  · change areaPartner P u y (F.components.symm (1,0))=_
    rw [areaPartner_apply,surfaceArea_in_frame F,ChartIndex.area_formula,sharp_in_frame F P h,
      ContinuousLinearEquiv.apply_symm_apply]
    simp [area,sharpCoords,partnerCoords]; ring
  · change areaPartner P u y (F.components.symm (0,1))=_
    rw [areaPartner_apply,surfaceArea_in_frame F,ChartIndex.area_formula,sharp_in_frame F P h,
      ContinuousLinearEquiv.apply_symm_apply]
    simp [area,sharpCoords,partnerCoords]; ring

set_option maxHeartbeats 1600000 in
private theorem scalar_rows_constant {H : Mat} {D : Scalar} {m : ℂ}
    (herm : ∀ j l, cj (H j l)=H l j) (closed : cofactorClosed D H) (mass : D*det H=C m)
    (c : ℂ) (f g : Scalar) :
    let v := holGradient f + multiplyVec (C c) (partner H (holGradient g))
    curl v=C c*cj (barDiv (raise H (holGradient g))) ∧
      D*Wirtinger.gauge H v=barDiv (multiplyVec D (raise H (holGradient f))) := by
  dsimp only
  have curlC (v : Vec) (k : ℂ) : curl (multiplyVec (C k) v)=C k*curl v := by
    simp only [curl,multiplyVec,Z,W_mul,W_C,zero_mul,zero_add]; ring
  have gaugeC (v : Vec) (k : ℂ) : Wirtinger.gauge H (multiplyVec (C k) v)=
      C k*Wirtinger.gauge H v := by
    simp only [Wirtinger.gauge,Fin.sum_univ_two,multiplyVec,B,W_mul,W_C,zero_mul,zero_add]; ring
  have cadd (u w : Vec) : curl (u+w)=curl u+curl w := by
    simp only [curl,Pi.add_apply,Z,W_add]; ring
  have gadd (u w : Vec) : Wirtinger.gauge H (u+w)=Wirtinger.gauge H u+Wirtinger.gauge H w := by
    simp only [Wirtinger.gauge,Fin.sum_univ_two,Pi.add_apply,B,W_add]; ring
  constructor
  · rw [cadd,gradient_curl,zero_add,curlC,curl_partner_div]
  · let k := C c
    have hg : D*Wirtinger.gauge H (partner H (holGradient g))=0 := by
      have h₀ : -(C m)*cj (curl (holGradient g))=0 := by rw [gradient_curl,cj_zero,mul_zero]
      exact (cofactor_flux closed (partner H (holGradient g))).symm.trans
        ((partner_flux_div herm mass (holGradient g)).trans h₀)
    rw [gadd,gaugeC,mul_add]
    change D*Wirtinger.gauge H (holGradient f)+D*(k*Wirtinger.gauge H (partner H (holGradient g)))=_
    rw [show D*(k*Wirtinger.gauge H (partner H (holGradient g)))=
      k*(D*Wirtinger.gauge H (partner H (holGradient g))) by ring,hg,mul_zero,add_zero]
    exact (cofactor_flux closed (holGradient f)).symm

theorem areaPartner_rows (P : BackgroundScale) (i : ChartIndex) (f g : Scalar) :
    let D := chartDensity P i
    let H := chartInverse P i
    let v := holGradient f + multiplyVec (C i.areaCoefficient) (partner H (holGradient g))
    curl v=C i.areaCoefficient*cj (barDiv (raise H (holGradient g))) ∧
      D*Wirtinger.gauge H v=barDiv (multiplyVec D (raise H (holGradient f))) :=
  scalar_rows_constant (inverse_hermitian P i) (chart_cofactor_closed P i) (chart_mass P i) i.areaCoefficient f g

end Ricci5.Kummer.Variational
