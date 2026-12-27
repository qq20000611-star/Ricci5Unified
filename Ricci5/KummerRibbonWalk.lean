import Ricci5.KummerRibbonCover

/-! # Spatial derivative of a relabelling that depends on the axial period -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Ribbon

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X W E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : X} {p : Spin × X} {u : Stroke} {b : Spin} {H : Sheet X} {K : Sheet W}
    {ψ : Spin × X → W} {f : Spin × X → E}
    {ι κ : Type*} [Fintype ι] [Fintype κ]

def walk (ψ : Spin × X → W) (u : Stroke) (y : Space X) : Space W :=
  (y.1,along ψ u y)
@[simp] theorem walk_centre (ψ : Spin × X → W) (u : Stroke) (x : X) :
    walk ψ u (0,x) = (0,ψ (u.value,x)) := by simp [walk,along]

theorem walk_d {z : Space X} (h : DifferentiableAt ℝ ψ (phase u z)) (y : Space X) :
    fderiv ℝ (walk ψ u) z y = (y.1,fderiv ℝ ψ (phase u z) (slope u z y)) := by
  rw [←along_d h]
  have g := h.comp z ((phase_smooth u).differentiable (by simp) z)
  exact DFunLike.congr_fun (((ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt.prodMk
    g.hasFDerivAt).fderiv) y

theorem shear_d {z : Space X} (h : DifferentiableAt ℝ ψ (phase u z))
    (l : ∀ w, fderiv ℝ ψ (phase u z) (flow H (phase u z) w) =
      K.lift (pad ψ (phase u z)) w) (y : Space X) :
    shear (K.horizontal u (walk ψ u z)) (fderiv ℝ (walk ψ u) z y) =
    ferry ψ (phase u z) (shear (H.horizontal u z) y) := by
  rw [walk_d h]
  apply space_ext
  · rw [q_shear]
    change y.1 = q (shear _ _)
    rw [q_shear]; rfl
  rw [v_shear]
  change fderiv ℝ ψ (phase u z) (slope u z y) +
      y.1 • (-K.lift (pad ψ (phase u z)) (u.tangent z.1)) =
    fderiv ℝ ψ (phase u z) (0,v (shear (H.horizontal u z) y))
  rw [←l,v_shear,smul_neg,←map_smul,←map_neg,←map_add]
  apply congrArg
  change (y.1 • u.tangent z.1,y.2) + -(y.1 • (u.tangent z.1,H.lift (phase u z) (u.tangent z.1))) =
    (0,y.2+y.1 • (-H.lift (phase u z) (u.tangent z.1)))
  apply Prod.ext <;> simp

end Ricci5.Ribbon
