import Ricci5.KummerHeatChangeSlices

/-! # The time derivative in a time-dependent chart -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.HeatChange

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

theorem time_split {L : Y →L[ℝ] ℝ} (v : Y) (h : v.1 = 1) :
    L v = L (dir none) + ∑ j, L (dir (some j)) * v.2 j := by
  have e : v = dir none + (0,v.2) := by ext <;> simp [dir,h]
  conv => lhs; rw [e,map_add]
  congr 1
  exact vec_expand (L.comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) v.2

theorem map_time (h : DifferentiableAt ℝ (moveTo φ) z) :
    (fderiv ℝ (moveTo φ) z (dir none)).1 = 1 := by
  have d : HasFDerivAt (@Prod.fst ℝ E) _ z := h.hasFDerivAt.fst
  have w := d.unique (hasFDerivAt_fst (𝕜:=ℝ) (p:=z))
  exact congrArg (fun L : Y →L[ℝ] ℝ => L (dir none)) w

theorem map_dt (h : DifferentiableAt ℝ (moveTo φ) z) (i : Ix) :
    (fderiv ℝ (moveTo φ) z (dir none)).2 i = pd none (φ i) z := by
  have d : HasFDerivAt (vec φ) _ z := h.hasFDerivAt.snd
  have w := proj_eval d.differentiableAt (dir none) i
  rw [d.fderiv] at w
  exact w

theorem rate_chain (p : 0 < T) (m : z ∈ slab T)
    (h : DifferentiableAt ℝ (moveTo φ) z) (c : DifferentiableAt ℝ F (moveTo φ z)) :
    rate T (F ∘ moveTo φ) z =
      rate T F (moveTo φ z) + ∑ j, ds j F (moveTo φ z) * rate T (φ j) z := by
  have w j : DifferentiableAt ℝ (φ j) z := differentiableAt_euclidean.mp h.snd j
  rw [rate_pd p m (c.comp _ h),pd,fderiv_comp z c h,ContinuousLinearMap.comp_apply,
    time_split _ (map_time h),rate_pd p (show moveTo φ z ∈ slab T from m) c]
  simp only [ds_pd c,map_dt h,fun j => rate_pd p m (w j)]
  rfl

end Ricci5.HeatChange
