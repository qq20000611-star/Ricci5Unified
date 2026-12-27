import Ricci5.KummerDirectionalBounds

/-! Quantitative Leibniz rule for a coefficient row applied to a jet.
The extra factor two at order zero comes from the two-point estimate. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Spatial
open Schauder
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Set E} {f g : E → Y} {α A B : ℝ} {k : ℕ}

omit [NormedSpace ℝ Y] in
theorem Osc.add (hf : Osc S α f A) (hg : Osc S α g B) : Osc S α (f+g) (A+B) := by
  refine ⟨add_nonneg hf.nn hg.nn,
    fun x hx => (norm_add_le _ _).trans (add_le_add (hf.val x hx) (hg.val x hx)),?_⟩
  intro x hx y hy
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.osc x hx y hy) (hg.osc x hx y hy))

theorem Control.add (hf : Control S α k f A) (hg : Control S α k g B) :
    Control S α k (f+g) (A+B) := by
  induction k generalizing f g with
  | zero => exact hf.base.add hg.base
  | succ n ih =>
    rw [Control]
    refine ⟨hf.base.add hg.base,fun x hx => (hf.diff x hx).add (hg.diff x hx),?_⟩
    intro v hv
    apply (ih (hf.step hv) (hg.step hv)).congr
    intro x hx
    filter_upwards [(hf.diff x hx).eventually (by simp),(hg.diff x hx).eventually (by simp)]
      with y fy gy
    exact DFunLike.congr_fun (fderiv_add (fy.differentiableAt one_ne_zero)
      (gy.differentiableAt one_ne_zero)) v

theorem Control.neg (hf : Control S α k f A) : Control S α k (-f) A := by
  have base {n : ℕ} {u : E → Y} (h : Control S α n u A) : Osc S α (-u) A := by
    refine ⟨h.base.nn,fun x hx => by simpa using h.base.val x hx,?_⟩
    intro x hx y hy
    rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,norm_sub_rev]
    exact h.base.osc x hx y hy
  induction k generalizing f with
  | zero => exact base hf
  | succ n ih =>
    rw [Control]
    refine ⟨base hf,fun x hx => (hf.diff x hx).neg,?_⟩
    intro v hv
    have e : dir v (-f) = -dir v f := by
      funext x
      simp only [dir,fderiv_neg,neg_apply,Pi.neg_apply]
    rw [e]
    exact ih (hf.step hv)

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem Osc.row {a : E → Y →L[ℝ] Z} (ha : Osc S α a A) (hf : Osc S α f B) :
    Osc S α (fun x => a x (f x)) (2*A*B) := by
  have an := ha.nn
  have bn := hf.nn
  refine ⟨by positivity,?_,?_⟩
  · intro x hx
    exact ((a x).le_of_opNorm_le (ha.val x hx) _).trans
      ((mul_le_mul_of_nonneg_left (hf.val x hx) an).trans (by nlinarith))
  intro x hx y hy
  have e : a x (f x) - a y (f y) = a x (f x - f y) + (a x - a y) (f y) := by
    rw [map_sub,sub_apply]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have one := ((a x).le_of_opNorm_le (ha.val x hx) _).trans
    (mul_le_mul_of_nonneg_left (hf.osc x hx y hy) an)
  have two := ((a x - a y).le_of_opNorm_le (ha.osc x hx y hy) _).trans
    (mul_le_mul_of_nonneg_left (hf.val y hy) (mul_nonneg an (Real.rpow_nonneg dist_nonneg _)))
  exact (add_le_add one two).trans_eq (by ring)

theorem Control.row {a : E → Y →L[ℝ] Z} (ha : Control S α k a A)
    (hf : Control S α k f B) :
    Control S α k (fun x => a x (f x)) (2^(k+1)*A*B) := by
  induction k generalizing a f with
  | zero => simpa [Control] using ha.base.row hf.base
  | succ n ih =>
    have nn := ha.base.nn
    have bn := hf.base.nn
    have le : 2*A*B ≤ 2^(n+1+1)*A*B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by norm_num) (by omega)) nn) bn
    rw [Control]
    refine ⟨(ha.base.row hf.base).mono (Subset.refl _) le,
      fun x hx => (ha.diff x hx).clm_apply (hf.diff x hx),?_⟩
    intro v hv
    have first := ih ha.drop (hf.step hv)
    have second := ih (ha.step hv) hf.drop
    apply ((first.add second).mono (Subset.refl _) (show _ ≤ 2^(n+1+1)*A*B by
      rw [pow_succ _ (n+1)]; exact le_of_eq (by ring))).congr
    intro x hx
    filter_upwards [(ha.diff x hx).eventually (by simp),(hf.diff x hx).eventually (by simp)]
      with y ay fy
    have e := ((ay.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (fy.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    simpa only [dir,Pi.add_apply,add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,add_comm] using DFunLike.congr_fun e v

end Ricci5.Kummer.Spatial
