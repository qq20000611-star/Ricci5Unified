import Ricci5.KummerSmoothPhysicalForms

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Both first-order rows under a nonlinear holomorphic change of coordinates.
The second derivative of the change cancels in the curl and in the
antiholomorphic derivative, for arbitrary real-differentiable covectors. -/
noncomputable section
open Function
namespace Ricci5.Kummer.HodgeAffine
open CanonicalForm Wirtinger ChartCompactness FibreWeight

def holomorphicPull (F w : C2 → C2) (z : C2) : C2 :=
  coefficients ((covMap (w (F z))).comp (fderiv ℂ F z))

theorem holomorphicPull_pair (F w : C2 → C2) (z v : C2) :
    covPair (holomorphicPull F w z) v=covPair (w (F z)) (fderiv ℂ F z v) := by
  rw [holomorphicPull,coefficients_eval,ContinuousLinearMap.comp_apply,covMap_apply]

private def pairL (t : C2) : C2 →L[ℝ] ℂ := (covMap t).restrictScalars ℝ

private theorem pairL_apply (t v : C2) : pairL t v=covPair v t := by
  change t.1*v.1+t.2*v.2=v.1*t.1+v.2*t.2
  ring

private theorem pair_hasFDerivAt {u v : C2 → C2} {A B : C2 →L[ℝ] C2} {p : C2}
    (hu : HasFDerivAt u A p) (hv : HasFDerivAt v B p) :
    HasFDerivAt (fun q => covPair (u q) (v q))
      ((pairL (v p)).comp A+(pairL (u p)).comp B) p := by
  have h := (hu.fst.mul hv.fst).add (hu.snd.mul hv.snd)
  convert h using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro t
  simp [pairL,covMap,ContinuousLinearMap.coe_restrictScalars']
  ring

private theorem evaluate_gradient {F : C2 → C2} {p : C2} (hF : ContDiffAt ℂ (⊤ : ℕ∞) F p) (t : C2) :
    HasFDerivAt (fun q => fderiv ℂ F q t)
      (((ContinuousLinearMap.apply ℂ C2 t).comp (fderiv ℂ (fderiv ℂ F) p)).restrictScalars ℝ) p := by
  exact (((ContinuousLinearMap.apply ℂ C2 t).hasFDerivAt.comp p
    ((hF.fderiv_right (m:=(⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)).hasFDerivAt).restrictScalars ℝ)

theorem pull_differentiable {F w : C2 → C2} {p : C2} (hF : ContDiffAt ℂ (⊤ : ℕ∞) F p)
    (hw : DifferentiableAt ℝ w (F p)) : DifferentiableAt ℝ (holomorphicPull F w) p := by
  have d := hw.hasFDerivAt.comp p (((hF.differentiableAt (by simp)).hasFDerivAt).restrictScalars ℝ)
  exact ((pair_hasFDerivAt d (evaluate_gradient hF (1,0))).prodMk
    (pair_hasFDerivAt d (evaluate_gradient hF (0,1)))).differentiableAt

private theorem pull_direction_pair {F w : C2 → C2} {p : C2} (hF : ContDiffAt ℂ (⊤ : ℕ∞) F p)
    (hw : DifferentiableAt ℝ w (F p)) (s t : C2) :
    covPair (fderiv ℝ (holomorphicPull F w) p s) t=
      covPair (fderiv ℝ w (F p) (fderiv ℂ F p s)) (fderiv ℂ F p t)+
      covPair (fderiv ℂ (fderiv ℂ F) p s t) (w (F p)) := by
  have hd := (pairL t).hasFDerivAt.comp p (pull_differentiable hF hw).hasFDerivAt
  have de := pair_hasFDerivAt (hw.hasFDerivAt.comp p
    (((hF.differentiableAt (by simp)).hasFDerivAt).restrictScalars ℝ)) (evaluate_gradient hF t)
  have e : (pairL t) ∘ holomorphicPull F w=(fun z => covPair (w (F z)) (fderiv ℂ F z t)) := by
    funext z; rw [Function.comp_apply,pairL_apply,holomorphicPull_pair]
  rw [e] at hd
  have v := congrArg (fun T : C2 →L[ℝ] ℂ => T s) (hd.unique de)
  simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,pairL_apply,
    ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.apply_apply,Function.comp_apply] using v

theorem pull_directional {F w : C2 → C2} {p : C2} (hF : ContDiffAt ℂ (⊤ : ℕ∞) F p)
    (hw : DifferentiableAt ℝ w (F p)) (b : Bool) (s t : C2) :
    directional b (fderiv ℝ (holomorphicPull F w) p) s t=
      directional b (fderiv ℝ w (F p)) (fderiv ℂ F p s) (fderiv ℂ F p t)+
        if b then 0 else covPair (fderiv ℂ (fderiv ℂ F) p s t) (w (F p)) := by
  have cs (c : ℂ) (v u : C2) : covPair (c • v) u=c*covPair v u := by
    simp [covPair,smul_eq_mul]; ring
  simp only [directional,pull_direction_pair hF hw,map_smul,ContinuousLinearMap.smul_apply,cs]
  cases b <;> simp [sign] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

theorem holomorphicPull_rows {F w : C2 → C2} {p : C2} (hF : ContDiffAt ℂ (⊤ : ℕ∞) F p)
    (hw : DifferentiableAt ℝ w (F p)) (μ : Fin 2 → ℝ) (v : Fin 2 → C2) :
    let J := fderiv ℂ F p
    let H := gram μ (fun l => J (v l))
    let D := fderiv ℝ w (F p)
    hodgeRows (gram μ v) (fderiv ℝ (holomorphicPull F w) p)=
      (area (J (axis 0)) (J (axis 1))*(hodgeRows H D).1,(hodgeRows H D).2) := by
  dsimp only
  apply Prod.ext
  · have c := directional_curl (gram μ v) (fderiv ℝ (holomorphicPull F w) p) (axis 0) (axis 1)
    have a : area (axis 0) (axis 1)=1 := by norm_num [area,axis]
    rw [a,one_mul,pull_directional hF hw,pull_directional hF hw] at c
    have sy := (hF.isSymmSndFDerivAt (by simp)).eq (axis 0) (axis 1)
    simp only [Bool.false_eq_true,if_false,sy,add_sub_add_right_eq_sub] at c
    exact c.symm.trans (directional_curl _ _ _ _)
  · simp only [gram_trace,pull_directional hF hw,if_true,add_zero]

end Ricci5.Kummer.HodgeAffine
