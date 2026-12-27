import Ricci5.KummerDirectionalProduct
import Ricci5.KummerMixedSpatialSource

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Conversion from ordered coordinate derivatives to unit directions.
Only the spatial letters are added. Existing parameter letters are kept. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer
open Schauder Schauder.SecondOrder Spatial Concentration

theorem Spatial.Control.scale {S : Set E} {α A c T : ℝ} {k : ℕ} {f : E → ℝ}
    (h : Control S α k f A) (hc : |c| ≤ T) : Control S α k (c • f) (T*A) := by
  have ht := (abs_nonneg c).trans hc
  have base {u : E → ℝ} (hu : Osc S α u A) : Osc S α (c • u) (T*A) := by
    refine ⟨mul_nonneg ht hu.nn,?_,?_⟩
    · intro x hx
      rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hc (hu.val x hx) (norm_nonneg _) ht
    · intro x hx y hy
      rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
      exact mul_le_mul hc (hu.osc x hx y hy) (norm_nonneg _) ht
  induction k generalizing f with
  | zero => exact base h.base
  | succ n ih =>
    rw [Control]
    refine ⟨base h.base,fun x hx => contDiffAt_const.smul (h.diff x hx),?_⟩
    intro v hv
    have eq : dir v (c • f) = c • dir v f := by
      funext x
      unfold dir
      rw [fderiv_const_smul_field]
      rfl
    rw [eq]
    exact ih (h.step hv)

namespace RealGeometry

theorem mixed_control_step {F : ℝ × E → ℝ} {o : E} {b s α C w A : ℝ} {k : ℕ}
    (l : List (Option I))
    (sm : ∀ x ∈ closedBall o s, ContDiffAt ℝ (⊤ : ℕ∞) F (b,x))
    (base : Osc (closedBall o s) α (fun x => w * mixD l F (b,x)) A)
    (axes : ∀ i : I, Control (closedBall o s) α k
      (fun x => w * mixD (some i :: l) F (b,x)) C) :
    Control (closedBall o s) α (k+1) (fun x => w * mixD l F (b,x)) (max A (4*C)) := by
  rw [Control]
  refine ⟨base.mono (Subset.refl _) (le_max_left _ _),?_,?_⟩
  · intro x hx
    have reg : ContDiffAt ℝ 1 (mixD l F) (b,x) :=
      (mixD_smooth (sm x hx) l).of_le (by simp)
    exact contDiffAt_const.mul (reg.comp x (contDiffAt_const.prodMk contDiffAt_id))
  intro v hv
  have pieces (i : I) := (axes i).scale (c:=v i) (T:=1) ((norm_le_pi_norm v i).trans hv)
  have parts := (((pieces 0).add (pieces 1)).add (pieces 2)).add (pieces 3)
  apply (parts.mono (Subset.refl _) (le_trans (by linarith : 1*C+1*C+1*C+1*C ≤ 4*C)
    (le_max_right A _))).congr
  intro x hx
  have reg : ContDiffAt ℝ 1 (mixD l F) (b,x) := (mixD_smooth (sm x hx) l).of_le (by simp)
  have ct : ContinuousAt (fun y : E => (b,y)) x := continuousAt_const.prodMk continuousAt_id
  filter_upwards [ct.eventually (reg.eventually (by simp))] with y hy
  let L : E →L[ℝ] (ℝ × E) := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  have pair : HasFDerivAt (fun z : E => (b,z)) L y :=
    (hasFDerivAt_const (𝕜:=ℝ) b y).prodMk (hasFDerivAt_id y)
  let T := w • (fderiv ℝ (mixD l F) (b,y)).comp L
  have d : HasFDerivAt (fun z : E => w * mixD l F (b,z)) T y :=
    (((hy.differentiableAt one_ne_zero).hasFDerivAt.comp y pair).const_smul w)
  unfold dir
  rw [d.fderiv]
  have exp : v = ∑ i, v i • (Pi.single i 1:E) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [exp,map_sum,Fin.sum_univ_four]
  simp only [map_smul,Pi.add_apply,Pi.smul_apply]
  rfl

end RealGeometry
end Ricci5.Kummer
