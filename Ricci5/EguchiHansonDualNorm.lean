import Ricci5.EguchiHansonMaximum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The dual norm and coordinate changes of one-forms on the complete EH
model. The maximum principle reduces the vanishing theorem to the local
Bochner inequality for this specific squared norm. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.EHMaximum
open CanonicalForm CapMetric

/-- A real covector is the real part of the complex covector A ds + B ϑ,
where ϑ = h dk + 2 k conjugate(s) ds. -/
def covalue (p u v : C2) : ℂ := u.1*v.1+u.2*vertical p v

def dualSquare (a : ℝ) (p u : C2) : ℝ :=
  (CapMetric.weight p.1)^2/Q a p*Complex.normSq u.1+4*Q a p*Complex.normSq u.2

/-- Every real covector admits this coframe representation. -/
def realCoeffs (p : C2) (α : C2 →L[ℝ] ℝ) : C2 :=
  let c₁ : ℂ := ⟨α (1,0),-α (Complex.I,0)⟩
  let c₂ : ℂ := ⟨α (0,1),-α (0,Complex.I)⟩
  (c₁-c₂/(CapMetric.weight p.1 : ℂ)*coefficient p,c₂/(CapMetric.weight p.1 : ℂ))

theorem realCoeffs_eval (p v : C2) (α : C2 →L[ℝ] ℝ) :
    (covalue p (realCoeffs p α) v).re=α v := by
  let c₁ : ℂ := ⟨α (1,0),-α (Complex.I,0)⟩
  let c₂ : ℂ := ⟨α (0,1),-α (0,Complex.I)⟩
  have hw : (CapMetric.weight p.1 : ℂ)≠0 := by exact_mod_cast (weight_pos p.1).ne'
  have he : covalue p (realCoeffs p α) v=c₁*v.1+c₂*v.2 := by
    change (c₁-c₂/_*coefficient p)*v.1+c₂/_*(_*v.2+coefficient p*v.1)=_
    field_simp [hw]; ring
  have hv : v=v.1.re • ((1,0) : C2)+v.1.im • ((Complex.I,0) : C2)+
      v.2.re • ((0,1) : C2)+v.2.im • ((0,Complex.I) : C2) := by
    ext <;> simp [Complex.real_smul]
  have ha := congrArg α hv
  simp only [map_add,map_smul,smul_eq_mul] at ha
  rw [he,ha]
  simp [c₁,c₂,Complex.mul_re]
  ring

private theorem covalue_I (p u v : C2) :
    covalue p u (Complex.I • v)=Complex.I*covalue p u v := by
  simp [covalue,vertical,smul_eq_mul]; ring

private theorem re_pair (z : ℂ) : z.re^2+(Complex.I*z).re^2=Complex.normSq z := by
  simp [Complex.mul_re,Complex.normSq_apply,pow_two]

/-- The dual energy is precisely the sum of the four real directional
squares divided by their metric lengths squared. -/
theorem dualSquare_frame (a : ℝ) (p u : C2) :
    let e (v : C2) := (covalue p u v).re^2+(covalue p u (Complex.I • v)).re^2
    dualSquare a p u=(CapMetric.weight p.1)^2/Q a p*e (horizontal p)+
      (4*Q a p)/(CapMetric.weight p.1)^2*e alongFibre := by
  dsimp only
  rw [covalue_I,covalue_I,re_pair,re_pair]
  have hh : covalue p u (horizontal p)=u.1 := by
    rw [covalue,vertical_horizontal]; simp [horizontal]
  have hv : covalue p u alongFibre=u.2*(CapMetric.weight p.1 : ℂ) := by
    rw [covalue,vertical_fibre]; simp [alongFibre]
  rw [hh,hv,Complex.normSq_mul,Complex.normSq_ofReal,dualSquare]
  field_simp [(weight_pos p.1).ne']

/-- The determinant of the uncut cap in these holomorphic charts is constant.
Its Ricci potential has zero complex Hessian, including on the bolt. -/
theorem logdet_levi_zero {a : ℝ} (ha : 0<a) (p v : C2) :
    lineLevi (fun y => Real.log (CapMetric.matrix (Q a y) 1 y).determinant) p v=0 := by
  have he : (fun y => Real.log (CapMetric.matrix (Q a y) 1 y).determinant)=
      fun _ : C2 => Real.log (1/4) := funext fun y => congrArg Real.log (determinant_matrix (Q_pos ha y).ne' 1 y)
  rw [he]
  simp [lineLevi]

def pullCoeffs (p u : C2) : C2 :=
  (-(p.1^2)⁻¹*u.1,(p.1^2/(Complex.normSq p.1:ℂ))*u.2)

theorem covalue_change {p : C2} (hp : p.1≠0) (u v : C2) :
    covalue (affineChange p) u (fderiv ℂ affineChange p v)=covalue p (pullCoeffs p u) v := by
  rw [covalue,vertical_change hp,change_derivative hp]
  unfold covalue pullCoeffs
  dsimp only
  ring

private theorem coeff_unique {p u v : C2} (h : ∀ w, covalue p u w=covalue p v w) : u=v := by
  have hf := h alongFibre
  change u.1*0+u.2*vertical p alongFibre=v.1*0+v.2*vertical p alongFibre at hf
  have hw : (CapMetric.weight p.1 : ℂ)≠0 := by exact_mod_cast (weight_pos p.1).ne'
  have h₂ : u.2=v.2 := by
    simpa [vertical,alongFibre,hw] using hf
  have h₁ := h (1,0)
  simp [covalue,h₂] at h₁
  exact Prod.ext h₁ h₂

/-- Equality of the covectors after pullback along the actual complex differential. -/
def CovectorsAgree (u : Bool → C2 → C2) : Prop :=
  ∀ i p, p.1≠0 → ∀ v, covalue (affineChange p) (u (!i) (affineChange p))
    (fderiv ℂ affineChange p v)=covalue p (u i p) v

theorem dualSquare_change {a : ℝ} (ha : 0<a) {p : C2} (hp : p.1≠0) (u : C2) :
    dualSquare a (affineChange p) u=dualSquare a p (pullCoeffs p u) := by
  have hQ : Q a (affineChange p)=Q a p := by rw [Q,fibreSquare_change hp]; rfl
  rw [dualSquare,hQ,dualSquare]
  change (CapMetric.weight p.1⁻¹)^2/Q a p*Complex.normSq u.1+_=_
  simp only [weight_inv hp,pullCoeffs,Complex.normSq_mul,Complex.normSq_neg,
    Complex.normSq_inv,map_pow,phase_norm hp,one_mul]
  field_simp [(Complex.normSq_pos.mpr hp).ne',(Q_pos ha p).ne']

theorem dualSquare_agrees {a : ℝ} (ha : 0<a) {u : Bool → C2 → C2} (hu : CovectorsAgree u) :
    Compatible (fun i p => dualSquare a p (u i p)) := by
  intro i p hp
  have he : pullCoeffs p (u (!i) (affineChange p))=u i p :=
    coeff_unique fun w => (covalue_change hp _ w).symm.trans (hu i p hp w)
  exact (dualSquare_change ha hp _).trans (congrArg (dualSquare a p) he)

theorem dualSquare_nonneg {a : ℝ} (ha : 0<a) (p u : C2) : 0≤dualSquare a p u := by
  unfold dualSquare
  have := Q_pos ha p
  have := Complex.normSq_nonneg u.1
  have := Complex.normSq_nonneg u.2
  positivity

theorem dualSquare_eq_zero {a : ℝ} (ha : 0<a) {p u : C2} : dualSquare a p u=0 ↔ u=0 := by
  constructor
  · intro he
    have hQ := Q_pos ha p
    have hw := weight_pos p.1
    have hA : 0<(CapMetric.weight p.1)^2/Q a p := by positivity
    have hB : 0<4*Q a p := by positivity
    have hn := (add_eq_zero_iff_of_nonneg (mul_nonneg hA.le (Complex.normSq_nonneg u.1))
      (mul_nonneg hB.le (Complex.normSq_nonneg u.2))).mp he
    exact Prod.ext (Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hn.1).resolve_left hA.ne'))
      (Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hn.2).resolve_left hB.ne'))
  · rintro rfl; simp [dualSquare]

theorem dualSquare_smooth {a : ℝ} (ha : 0<a) {u : C2 → C2} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 2 (fun p => dualSquare a p (u p)) := by
  have hQ : ContDiff ℝ 2 (Q a) :=
    (contDiff_const.add fibreSquare_smooth).sqrt (fun p => (add_pos_of_pos_of_nonneg
      (pow_pos ha 4) (fibreSquare_nonneg p)).ne')
  have ht : (2:WithTop ℕ∞)≤(↑(⊤:ℕ∞):WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hnorm := normSq_smooth.of_le ht
  have hweight := weight_smooth.of_le ht
  exact ((((hweight.comp contDiff_fst).pow 2).div hQ (fun p => (Q_pos ha p).ne')).mul
    (hnorm.comp (contDiff_fst.comp hu))).add
      ((contDiff_const.mul hQ).mul (hnorm.comp (contDiff_snd.comp hu)))

/-- For a decaying actual one-form, it suffices to derive the remaining
pointwise Bochner inequality for its dual metric energy. -/
theorem oneForm_zero_of_bochner {a δ : ℝ} (ha : 0<a) (hδ : δ<0) {u : Bool → C2 → C2}
    (hs : ∀ i, ContDiff ℝ 2 (u i)) (hu : CovectorsAgree u)
    (hB : ∀ i p, 0≤lap a (fun y => dualSquare a y (u i y)) p)
    (hg : ∃ C R : ℝ, ∀ i p, R≤fibreSquare p →
      dualSquare a p (u i p)≤C*(1+fibreSquare p)^(δ/2)) : ∀ i p, u i p=0 := by
  obtain ⟨C,R,H⟩ := hg
  have ht : Tendsto (fun t : ℝ => C*(1+t)^(δ/2)) atTop (𝓝 0) := by
    have ht₀ : Tendsto (fun t : ℝ => 1+t) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    have ht₁ := (tendsto_rpow_neg_atTop (show 0< -(δ/2) by linarith)).comp ht₀
    simpa [Function.comp_def] using (tendsto_const_nhds (x:=C) (f:=atTop)).mul ht₁
  have hinfty (ε : ℝ) (hε : 0<ε) : ∃ M : ℝ, ∀ i p, M≤fibreSquare p → dualSquare a p (u i p)≤ε := by
    obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
    exact ⟨max R M,fun i p hp => (H i p ((le_max_left _ _).trans hp)).trans
      (hM _ ((le_max_right _ _).trans hp)).le⟩
  intro i p
  apply (dualSquare_eq_zero ha (p:=p)).mp
  exact decaying_subharmonic_zero ha (fun j => dualSquare_smooth ha (hs j))
    (dualSquare_agrees ha hu) (fun _ _ => dualSquare_nonneg ha _ _) hB hinfty i p

end Ricci5.Kummer.EHMaximum
