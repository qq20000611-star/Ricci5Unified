import Ricci5.EguchiHansonFrameHessian
import Ricci5.EguchiHansonLeftForm
import Ricci5.EguchiHansonTensorModes

/-! Pointwise Weitzenböck identity for the actual Eguchi--Hanson
Lichnerowicz operator on the left quaternion summand. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a : ℝ} {x : Space4}

variable {H : Field}

theorem hess_left (a : ℝ) (h : ∀ᶠ y in 𝓝 x, LeftForm (H y)) (i j : Fin 4) :
    LeftForm (hess a H x i j) := by
  have d : ∀ᶠ y in 𝓝 x, LeftForm (frameNabla a H j y) :=
    (eventually_eventually_nhds.mpr h).mono fun _ hy => LeftForm.nabla a hy j
  exact (LeftForm.nabla a d i).sub (LeftForm.sum _ (fun l => (LeftForm.nabla a h l).scale _))

set_option maxHeartbeats 800000 in
theorem left_weitzenbock (ha : 0<a) (hx : x∈chart a) (h : C2 H x)
    (hs : ∀ᶠ y in 𝓝 x, LeftForm (H y)) {P : Mat4} (hp : LeftForm P) :
    contract P (tensorLichnerowicz a H x)=4*contract P (divGradient (hess a H x)) := by
  rw [tensorLichnerowicz,←frame_trace]
  exact weitzenbock hp (hess_left a hs) (ricci ha hx h)

theorem lich_left (a : ℝ)
    (hs : ∀ᶠ y in 𝓝 x, LeftForm (H y)) : LeftForm (tensorLichnerowicz a H x) := by
  have d (i : Fin 4) : LeftForm (hess a H x i i) := hess_left a hs i i
  have t : LeftForm (frameRoughLaplacian a H x) := LeftForm.sum _ d
  obtain ⟨v,h⟩ := hs.self_of_nhds
  unfold tensorLichnerowicz
  apply t.add
  rw [h,curvatureAction_formula,two_smul,Fin.sum_univ_three]
  have e (n : Fin 3) : LeftForm (generator n*quaternionMatrix v*generator n) := by
    let A := generator n
    have s : LeftForm A := ⟨_,rfl⟩
    have w : LeftForm (quaternionMatrix v) := ⟨_,rfl⟩
    have u := (s.bracket (s.bracket w)).scale (-(1/2))
    have eq : A*quaternionMatrix v*A=(-(1/2) : ℝ) •
        (A*(A*quaternionMatrix v-quaternionMatrix v*A)-(A*quaternionMatrix v-quaternionMatrix v*A)*A)-
        quaternionMatrix v := by
      rw [Matrix.mul_sub,Matrix.sub_mul,←Matrix.mul_assoc A A,Matrix.mul_assoc _ A A,
        show A*A=-(1:Mat4) from generator_square n]
      simp only [Matrix.neg_mul,Matrix.mul_neg,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
      funext b k
      simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply]
      ring
    rw [show generator n=A from rfl,eq]
    exact u.sub w
  have f (n : Fin 3) := (e n).scale (eigenvalue a n (x 0))
  have r := ((f 0).add (f 1)).add (f 2)
  exact r.add r

end Ricci5.EguchiHanson.AngularForms.FrameJet
