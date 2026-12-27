import Ricci5.KummerB4Chain
import Ricci5.KummerB4Exterior

/-! # The actual second derivative of the pulled-back metric -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ : V → V} {g h : V → Form V} {p : V}

theorem Pullback.spatial (e : Pullback φ g h p)
    (c : ContDiffAt ℝ 3 φ p) (a : ContDiffAt ℝ 2 g (φ p)) (b : ContDiffAt ℝ 2 h p)
    (J : V ≃L[ℝ] V) (hj : J.toContinuousLinearMap = fderiv ℝ φ p) :
    (change c J hj).Pulls (Residual.spatial g (φ p)) (Residual.spatial h p) := by
  have id (x : V) : J x = fderiv ℝ φ p x := DFunLike.congr_fun hj x
  constructor
  · intro x y
    exact (e.self_of_nhds x y).trans (by change _ = g (φ p) (J x) (J y); rw [id,id])
  · intro x y z
    dsimp only [change,Residual.spatial,Jet.d,Jet.val]
    rw [id,id,id]
    exact e.first c a b x y z
  intro t x y z
  have a₁ : ContDiffAt ℝ 1 (fderiv ℝ g) (φ p) := a.fderiv_right (by norm_num)
  have b₁ : ContDiffAt ℝ 1 (fderiv ℝ h) p := b.fderiv_right (by norm_num)
  have c₂ : ContDiffAt ℝ 2 (fderiv ℝ φ) p := c.fderiv_right (by norm_num)
  have c₁ : ContDiffAt ℝ 1 (second φ) p := c₂.fderiv_right (by norm_num)
  have u := line (b₁.differentiableAt one_ne_zero) t
  have v := along_comp (c.differentiableAt (by norm_num)) (a.differentiableAt (by norm_num)) t
  have w := along_comp (c.differentiableAt (by norm_num)) (a₁.differentiableAt one_ne_zero) t
  have j := line (c₂.differentiableAt (by norm_num)) t
  have k := line (c₁.differentiableAt one_ne_zero) t
  have h₁ := ((w.clm_apply (evald j x)).clm_apply (evald j y)).clm_apply (evald j z)
  have h₂ := (v.clm_apply (evald (evald k x) y)).clm_apply (evald j z)
  have h₃ := (v.clm_apply (evald j y)).clm_apply (evald (evald k x) z)
  have step := (h₁.add h₂).add h₃
  have res := (evald (evald (evald u x) y) z).unique
    (step.congr_of_eventuallyEq (by
      filter_upwards [(ray_tendsto p t).eventually e.eventually_nhds,
        (ray_tendsto p t).eventually (c.eventually (by simp)),
        (ray_tendsto p t).eventually (b.eventually (by simp)),
        (c.continuousAt.tendsto.comp (ray_tendsto p t)).eventually (a.eventually (by simp))]
        with r hq hr hb ha
      exact Pullback.first hq hr ha hb x y z))
  dsimp only [change,Residual.spatial,Jet.d,Jet.dd,Jet.val]
  simp only [id,third,second]
  simp only [ray_zero,add_apply,second] at res
  linarith only [res]

end Ricci5.Kummer.Residual
