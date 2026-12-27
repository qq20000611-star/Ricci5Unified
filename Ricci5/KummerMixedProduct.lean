import Ricci5.KummerMixedControl

/-! Parameter product rules on spatially controlled rows. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Spatial
open Schauder
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set E} {α A B : ℝ} {u : X} {f g : E → X → Y} {k n : ℕ}

theorem Mixed.add (h : Mixed S α k u n f A) (j : Mixed S α k u n g B) :
    Mixed S α k u n (f+g) (A+B) := by
  induction n generalizing f g with
  | zero =>
    refine ⟨?_,h.base.add j.base⟩
    intro x hx
    filter_upwards [h.smooth x hx,j.smooth x hx] with y hy jy
    exact hy.add jy
  | succ m ih =>
    refine ⟨?_,h.base.add j.base,?_⟩
    · intro x hx
      filter_upwards [h.smooth x hx,j.smooth x hx] with y hy jy
      exact hy.add jy
    intro d hd
    apply (ih (h.step hd) (j.step hd)).congr
    intro x hx
    filter_upwards [h.smooth x hx,j.smooth x hx] with y hy jy
    filter_upwards [(hy.of_le (m:=1) (by simp)).eventually (by simp),
      (jy.of_le (m:=1) (by simp)).eventually (by simp)] with p hp jp
    exact DFunLike.congr_fun (fderiv_add (hp.differentiableAt one_ne_zero)
      (jp.differentiableAt one_ne_zero)) d

theorem Mixed.neg (h : Mixed S α k u n f A) : Mixed S α k u n (-f) A := by
  have sm : ParamSmooth S u (-f) := by
    intro x hx
    filter_upwards [h.smooth x hx] with y hy
    exact hy.neg
  induction n generalizing f with
  | zero => exact ⟨sm,h.base.neg⟩
  | succ m ih =>
    refine ⟨sm,h.base.neg,?_⟩
    intro d hd
    have e : pd d (-f) = -pd d f := by
      funext x p
      simp only [pd,Pi.neg_apply,fderiv_neg,neg_apply]
    rw [e]
    exact ih (h.step hd) (e ▸ sm.pd d)

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem Mixed.row {a : E → X → Y →L[ℝ] Z} (ha : Mixed S α k u n a A)
    (hf : Mixed S α k u n f B) :
    Mixed S α k u n (fun x p => a x p (f x p)) (2^n * (2^(k+1)*A*B)) := by
  induction n generalizing a f with
  | zero =>
    rw [pow_zero,one_mul]
    refine ⟨?_,ha.base.row hf.base⟩
    intro x hx
    filter_upwards [ha.smooth x hx,hf.smooth x hx] with y ay fy
    exact ay.clm_apply fy
  | succ m ih =>
    have an := ha.base.base.nn
    have bn := hf.base.base.nn
    refine ⟨?_,(ha.base.row hf.base).mono (Subset.refl _)
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))),?_⟩
    · intro x hx
      filter_upwards [ha.smooth x hx,hf.smooth x hx] with y ay fy
      exact ay.clm_apply fy
    intro d hd
    have left := ih ha.drop (hf.step hd)
    have right := ih (ha.step hd) hf.drop
    apply ((left.add right).mono (Subset.refl _)
      (show _ ≤ 2^(m+1) * (2^(k+1)*A*B) from le_of_eq (by ring))).congr
    intro x hx
    filter_upwards [ha.smooth x hx,hf.smooth x hx] with y ay fy
    filter_upwards [(ay.of_le (m:=1) (by simp)).eventually (by simp),
      (fy.of_le (m:=1) (by simp)).eventually (by simp)] with p ap fp
    have e := ((ap.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (fp.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    simpa only [pd,Pi.add_apply,add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,add_comm] using DFunLike.congr_fun e d

theorem Mixed.row_deriv {a : E → X → Y →L[ℝ] Z} {C : ℝ}
    (h : Mixed S α k u (n+1) (fun x p => a x p (f x p)) C)
    (ha : Mixed S α k u (n+1) a A) (hf : Mixed S α k u n f B)
    {d : X} (hd : ‖d‖ ≤ 1) :
    Mixed S α k u n (fun x p => a x p (pd d f x p)) (C + 2^n * (2^(k+1)*A*B)) := by
  apply ((h.step hd).add ((ha.step hd).row hf).neg).congr
  intro x hx
  filter_upwards [ha.smooth x hx,hf.smooth x hx] with y ay fy
  filter_upwards [(ay.of_le (m:=1) (by simp)).eventually (by simp),
    (fy.of_le (m:=1) (by simp)).eventually (by simp)] with p ap fp
  have e := ((ap.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (fp.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  simp only [pd,Pi.add_apply,Pi.neg_apply,e,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  abel

end Ricci5.Kummer.Spatial
