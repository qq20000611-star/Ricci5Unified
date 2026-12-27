import Ricci5.KummerRealHessianTrace

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Divergence of the metric gradient in real Kummer coordinates. The
identification uses actual first derivatives of a real smooth function and
true volume and dual metric coefficients, with no differentiated chart
coefficient supplied as a hypothesis. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric MetricRigidity Wirtinger

def realLift (u : C2 → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) : Scalar :=
  pack (fun x => (u x : ℂ)) (Complex.ofRealCLM.contDiff.comp hu)

theorem dir_realLift (u : C2 → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (p v : C2) :
    (dir v (realLift u hu)).val p=(fderiv ℝ u p v : ℂ) := by
  have e := Complex.ofRealCLM.hasFDerivAt.comp p ((hu.differentiable (by simp) p).hasFDerivAt)
  change fderiv ℝ (Complex.ofRealCLM ∘ u) p v=_
  rw [e.fderiv]
  rfl

def realFlux (P : BackgroundScale) (i : ChartIndex) (u : C2 → ℝ) (k : Fin 4) (p : C2) : ℝ :=
  ∑ l, realGram (adjForm (P.chartMatrix i p)) k l*fderiv ℝ u p (realAxes l)

def complexFlux (P : BackgroundScale) (i : ChartIndex) (u : C2 → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) : Vec :=
  multiplyVec (chartDensity P i) (raise (chartInverse P i) (holGradient (realLift u hu)))

private theorem flux_entry (P : BackgroundScale) (i : ChartIndex) (u : C2 → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (j : Fin 2) (p : C2) :
    (complexFlux P i u hu j).val p =
      1/2*((adjForm (P.chartMatrix i p)).matrix 0 j*(Z 0 (realLift u hu)).val p+
           (adjForm (P.chartMatrix i p)).matrix 1 j*(Z 1 (realLift u hu)).val p) := by
  simp only [complexFlux,multiplyVec,raise,Fin.sum_univ_two,holGradient,mul_apply,add_apply]
  have e (l : Fin 2) := density_inverse_entry P i p l j
  simp only [mul_apply] at e
  linear_combination (norm := ring_nf) (Z 0 (realLift u hu)).val p*e 0+(Z 1 (realLift u hu)).val p*e 1

/-- The real density-weighted gradient is obtained from two complex fluxes. -/
theorem flux_coordinates (P : BackgroundScale) (i : ChartIndex) (u : C2 → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (p : C2) :
    let v := complexFlux P i u hu
    realFlux P i u 0 p=4*((v 0).val p).re ∧ realFlux P i u 1 p= -4*((v 0).val p).im ∧
    realFlux P i u 2 p=4*((v 1).val p).re ∧ realFlux P i u 3 p= -4*((v 1).val p).im := by
  dsimp only
  rw [flux_entry,flux_entry]
  simp only [realFlux,Fin.sum_univ_four,realGram,adjForm,Form.matrix,realAxes,Matrix.of_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Complex.neg_re,Complex.neg_im,
    zero_mul,add_zero,zero_add,Z,W,add_apply,mul_apply,C_apply,sign,Bool.false_eq_true,
    if_false,dir_realLift]
  constructor
  · simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    ring
  constructor
  · simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    ring
  constructor <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring

private theorem diff_re (c : ℝ) (f : Scalar) (p v : C2) :
    fderiv ℝ (fun x => c*(f.val x).re) p v = c*((dir v f).val p).re := by
  have h := Complex.reCLM.hasFDerivAt.comp p (diff f p).hasFDerivAt
  have h' := h.const_mul c
  exact congrArg (fun L : C2 →L[ℝ] ℝ => L v) h'.fderiv

private theorem diff_im (c : ℝ) (f : Scalar) (p v : C2) :
    fderiv ℝ (fun x => c*(f.val x).im) p v = c*((dir v f).val p).im := by
  have h := Complex.imCLM.hasFDerivAt.comp p (diff f p).hasFDerivAt
  have h' := h.const_mul c
  exact congrArg (fun L : C2 →L[ℝ] ℝ => L v) h'.fderiv

/-- Coordinate Voss--Weyl numerator. Dividing by the positive chart density
gives the scalar Laplace--Beltrami operator in that chart. -/
theorem coordinate_divergence (P : BackgroundScale) (i : ChartIndex) (u : C2 → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (p : C2) :
    (∑ k, fderiv ℝ (realFlux P i u k) p (realAxes k)) =
      8*((barDiv (complexFlux P i u hu)).val p).re := by
  let F := complexFlux P i u hu
  have h := flux_coordinates P i u hu
  have e₀ : realFlux P i u 0=(fun x => 4*((F 0).val x).re) := funext (fun x => (h x).1)
  have e₁ : realFlux P i u 1=(fun x => -4*((F 0).val x).im) := funext (fun x => (h x).2.1)
  have e₂ : realFlux P i u 2=(fun x => 4*((F 1).val x).re) := funext (fun x => (h x).2.2.1)
  have e₃ : realFlux P i u 3=(fun x => -4*((F 1).val x).im) := funext (fun x => (h x).2.2.2)
  rw [Fin.sum_univ_four,e₀,e₁,e₂,e₃,diff_re,diff_im,diff_re,diff_im]
  change _=8*((barDiv F).val p).re
  simp [realAxes,barDiv,B,W,sign,Complex.add_re,Complex.mul_re]
  ring

end Ricci5.Kummer.RealGeometry
