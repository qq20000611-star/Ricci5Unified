import Ricci5.EguchiHansonBochnerMetric
import Ricci5.KummerExteriorWirtinger

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The weighted one-form kernel on the complete Eguchi–Hanson bubble.
Here d is mathlib's exterior derivative, the three positive two-form
components are evaluated in the oriented orthogonal complex frame, and
δ is minus the divergence of the metric dual in the constant-volume chart. -/
noncomputable section
namespace Ricci5.Kummer.EHMaximum
open CanonicalForm CapMetric Wirtinger

def sharpComponent (h : Mat) (w : Vec) (j : Fin 2) := C 2*cj (raise h w j)

def sharpVector (h : Mat) (w : Vec) (p : C2) : C2 :=
  ((sharpComponent h w 0).val p,(sharpComponent h w 1).val p)

/-- Lowering the constructed vector with the actual Hermitian coframe
recovers the input covector on every real tangent direction. -/
theorem sharp_metric_dual {a : ℝ} (ha : 0<a) (u : C2 → C2) (hs : ContDiff ℝ (⊤ : ℕ∞) u) (p t : C2) :
    let X:=sharpVector (inverse a ha) (affineCoeffs u hs) p
    (Q a p/(CapMetric.weight p.1)^2:ℂ)*star X.1*t.1+
      (1/(4*Q a p):ℂ)*star (vertical p X)*vertical p t=covalue p (u p) t := by
  have hr : (Q a p:ℂ)≠0 := by exact_mod_cast (Q_pos ha p).ne'
  have hh : (CapMetric.weight p.1:ℂ)≠0 := by exact_mod_cast (weight_pos p.1).ne'
  dsimp only
  simp only [sharpVector,sharpComponent,mul_apply,C_apply,cj_apply,raise,Fin.sum_univ_two,
    inverse,affineCoeffs,Matrix.cons_val_zero,Matrix.cons_val_one,add_apply,mul_apply,neg_apply,
    C_apply,cj_apply,pack_apply,coord_s,coord_k,hinv,qinv,reciprocal_val,qfun_val,hfun_val,
    covalue,vertical,coefficient]
  simp
  field_simp [hr,hh]
  simp only [starRingEnd_apply]
  ring

def codifferential (h : Mat) (w : Vec) (p : C2) : ℝ := -∑ j,
  (((dir (axis j) (sharpComponent h w j)).val p).re+
   ((dir (Complex.I • axis j) (sharpComponent h w j)).val p).im)

theorem codifferential_gauge {h : Mat} (m : KahlerVolume h) (w : Vec) (p : C2) :
    codifferential h w p= -4*((gauge h w).val p).re := by
  rw [←gauge_divergence m]
  simp [codifferential,sharpComponent,Fin.sum_univ_two,B,W,sign,dir_mul,dir_C,dir_cj,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring

theorem gauge_frame {a : ℝ} (ha : 0<a) (w : Vec) (p : C2) :
    (gauge (inverse a ha) w).val p=∑ k, (frameWeight a p k:ℂ)*row true w p (frame p k) (frame p k) := by
  have H (i j : Fin 2) := inverse_frame ha p i j
  change ∀ i j, (inverse a ha i j).val p=_ at H
  simp only [Wirtinger.gauge,Fin.sum_univ_two,add_apply,mul_apply,H,row_trace,Fin.sum_univ_two]
  ring

/-- The four real components of (δ α, d⁺ α), in the order divergence,
Kähler trace, real and imaginary holomorphic volume rows. -/
structure HodgeEquations (a : ℝ) (ha : 0<a) (w : Vec) : Prop where
  coclosed : ∀ p, codifferential (inverse a ha) w p=0
  trace_zero : ∀ p, ∑ k, (2*frameWeight a p k)*
    Forms.dOne (realForm w) p ![frame p k,Complex.I • frame p k]=0
  cross_real : ∀ p, let v:=horizontal p; let t:=alongFibre
    Forms.dOne (realForm w) p ![v,t]-Forms.dOne (realForm w) p ![Complex.I • v,Complex.I • t]=0
  cross_imag : ∀ p, let v:=horizontal p; let t:=alongFibre
    Forms.dOne (realForm w) p ![v,Complex.I • t]+Forms.dOne (realForm w) p ![Complex.I • v,t]=0

theorem hodge_complex {a : ℝ} {ha : 0<a} {w : Vec} (h : HodgeEquations a ha w) :
    curl w=0 ∧ gauge (inverse a ha) w=0 := by
  constructor
  · apply Wirtinger.ext; intro p
    have hr := h.cross_real p
    have hi := h.cross_imag p
    dsimp only at hr hi
    rw [exterior_cross_real] at hr
    rw [exterior_cross_imag] at hi
    simp only [horizontal,alongFibre,mul_one,mul_zero,sub_zero,one_mul] at hr hi
    change (curl w).val p=0
    apply Complex.ext <;> change _=0 <;> linarith
  · apply Wirtinger.ext; intro p
    have hr := h.coclosed p
    rw [codifferential_gauge (inverse_volume ha)] at hr
    have hi := h.trace_zero p
    simp only [exterior_trace,Fin.sum_univ_two] at hi
    apply Complex.ext
    · change ((Wirtinger.gauge (inverse a ha) w).val p).re=0; linarith
    · change ((Wirtinger.gauge (inverse a ha) w).val p).im=0
      rw [gauge_frame ha,Fin.sum_univ_two]
      simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
      linarith

/-- Negative-weight, smooth kernel of d* ⊕ d⁺ is zero, in both affine
charts and for every positive Eguchi–Hanson scale. -/
theorem weighted_oneForm_kernel_zero {a δ : ℝ} (ha : 0<a) (hδ : δ<0) {u : Bool → C2 → C2}
    (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (u i)) (hu : CovectorsAgree u)
    (hD : ∀ i, HodgeEquations a ha (affineCoeffs (u i) (hs i)))
    (hg : ∃ C R : ℝ, ∀ i p, R≤fibreSquare p →
      dualSquare a p (u i p)≤C*(1+fibreSquare p)^(δ/2)) : ∀ i p, u i p=0 := by
  apply oneForm_zero_of_bochner ha hδ (fun i => (hs i).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))) hu _ hg
  intro i p
  obtain ⟨hc,ht⟩ := hodge_complex (hD i)
  exact chart_bochner ha (u i) (hs i) hc ht p

/-- Unit complex vectors for the actual Riemannian metric. Their real and
imaginary directions give the positively oriented orthonormal four-frame. -/
def unitFrame (a : ℝ) (p : C2) (i : Fin 2) : C2 :=
  Real.sqrt (2*frameWeight a p i) • frame p i

theorem unitFrame_energy {a : ℝ} (ha : 0<a) (p : C2) (z t : ℂ) :
    energy (Q a p) 1 p (z • unitFrame a p 0+t • unitFrame a p 1)=Complex.normSq z+Complex.normSq t := by
  have hv (j : Fin 2) (b : ℂ) : b • unitFrame a p j=
      (b*(Real.sqrt (2*frameWeight a p j):ℂ)) • frame p j := by
    rw [mul_smul]; rfl
  rw [hv,hv]
  change energy (Q a p) 1 p (_ • horizontal p+_ • alongFibre)=_
  rw [orthogonal_energy,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_ofReal]
  have hn (i : Fin 2) : 0≤2*frameWeight a p i := mul_nonneg (by norm_num) (frameWeight_pos ha p i).le
  rw [Real.mul_self_sqrt (hn 0),Real.mul_self_sqrt (hn 1)]
  simp [frameWeight]
  field_simp [(weight_pos p.1).ne',(Q_pos ha p).ne']; ring

/-- Vanishing of the self-dual projection in a positively oriented
orthonormal frame, using *e01=e23, *e02=-e13, *e03=e12. -/
def SelfDualPartZero (a : ℝ) (w : Vec) : Prop := ∀ p,
  let X:=unitFrame a p 0
  let Y:=unitFrame a p 1
  let d (v t : C2) := Forms.dOne (realForm w) p ![v,t]
  d X (Complex.I • X)+d Y (Complex.I • Y)=0 ∧
  d X Y-d (Complex.I • X) (Complex.I • Y)=0 ∧
  d X (Complex.I • Y)+d (Complex.I • X) Y=0

private theorem exterior_smul (w : Vec) (p v t : C2) (c d : ℝ) :
    Forms.dOne (realForm w) p ![c • v,d • t]=c*d*Forms.dOne (realForm w) p ![v,t] := by
  rw [Forms.dOne_apply ((realForm_smooth w).differentiable (by norm_num) p),
    Forms.dOne_apply ((realForm_smooth w).differentiable (by norm_num) p)]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem hodge_of_orthonormal {a : ℝ} {ha : 0<a} {w : Vec}
    (hδ : ∀ p, codifferential (inverse a ha) w p=0) (hp : SelfDualPartZero a w) :
    HodgeEquations a ha w := by
  have eqs (p : C2) := hp p
  have ri (r : ℝ) (v : C2) : Complex.I • (r • v)=r • (Complex.I • v) := smul_comm _ _ _
  simp only [unitFrame,ri,exterior_smul] at eqs
  have hsq (p : C2) (i : Fin 2) :
      Real.sqrt (2*frameWeight a p i)*Real.sqrt (2*frameWeight a p i)=2*frameWeight a p i :=
    Real.mul_self_sqrt (mul_nonneg (by norm_num) (frameWeight_pos ha p i).le)
  have hpos (p : C2) : 0<Real.sqrt (2*frameWeight a p 0)*Real.sqrt (2*frameWeight a p 1) :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) (frameWeight_pos ha p 0)))
      (Real.sqrt_pos.mpr (mul_pos (by norm_num) (frameWeight_pos ha p 1)))
  refine ⟨hδ,fun p => ?_,fun p => ?_,fun p => ?_⟩
  · simpa only [Fin.sum_univ_two,hsq] using (eqs p).1
  · have he := (eqs p).2.1
    rw [←mul_sub] at he
    exact (mul_eq_zero.mp he).resolve_left (hpos p).ne'
  · have he := (eqs p).2.2
    rw [←mul_add] at he
    exact (mul_eq_zero.mp he).resolve_left (hpos p).ne'

/-- The geometric statement with the codifferential and the self-dual
projection in an orthonormal frame as separate hypotheses. -/
theorem weighted_hodge_kernel_zero {a δ : ℝ} (ha : 0<a) (hδ : δ<0) {u : Bool → C2 → C2}
    (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (u i)) (hu : CovectorsAgree u)
    (hc : ∀ i p, codifferential (inverse a ha) (affineCoeffs (u i) (hs i)) p=0)
    (hp : ∀ i, SelfDualPartZero a (affineCoeffs (u i) (hs i)))
    (hg : ∃ C R : ℝ, ∀ i p, R≤fibreSquare p →
      dualSquare a p (u i p)≤C*(1+fibreSquare p)^(δ/2)) : ∀ i p, u i p=0 :=
  weighted_oneForm_kernel_zero ha hδ hs hu (fun i => hodge_of_orthonormal (hc i) (hp i)) hg

end Ricci5.Kummer.EHMaximum
