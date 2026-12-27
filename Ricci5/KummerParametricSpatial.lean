import Ricci5.KummerSchauderKernel
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Smooth dependence of spatial jets on the joint time, parameter
and position variable. Spatial differentiation freezes both parameters. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open Schauder

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : (ℝ × X) × E → V} {p : (ℝ × X) × E}

theorem spatial_smooth (hf : ContDiffAt ℝ (⊤ : ℕ∞) F p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : (ℝ × X) × E => fderiv ℝ (fun x => F (z.1,x)) z.2) p := by
  have expand : ContDiffAt ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun (z : (ℝ × X) × E) x => F (z.1,x))) (p,p.2) :=
    hf.comp (p,p.2) (f := fun u : ((ℝ × X) × E) × E => (u.1.1,u.2))
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact expand.fderiv contDiffAt_snd (by simp)

theorem spatial_one (hf : ContDiffAt ℝ (⊤ : ℕ∞) F p) :
    ContDiffAt ℝ 1 (fun z : (ℝ × X) × E => fderiv ℝ (fun x => F (z.1,x)) z.2) p :=
  (spatial_smooth hf).of_le (by simp)

theorem spatial_two (hf : ContDiffAt ℝ (⊤ : ℕ∞) F p) :
    ContDiffAt ℝ 1 (fun z : (ℝ × X) × E =>
      fderiv ℝ (fderiv ℝ (fun x => F (z.1,x))) z.2) p :=
  spatial_one (spatial_smooth hf)

local instance secondSpatialGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] V) := inferInstance
local instance secondSpatialSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] V) := inferInstance

theorem spatial_three (hf : ContDiffAt ℝ (⊤ : ℕ∞) F p) :
    ContDiffAt ℝ 1 (fun z : (ℝ × X) × E =>
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x => F (z.1,x)))) z.2) p :=
  spatial_two (spatial_smooth hf)

end Ricci5.Kummer.RealGeometry
