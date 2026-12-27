import Ricci5.KummerCoframeCorrect
import Ricci5.KummerMountRaw

/-! # Curvature transport for a shear with one nonsmooth derivative -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Coframe

open Kummer.Residual
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A : Space X → Lin W X} {δ : ℝ → W} {p : Space X} {F : Space X → Space X}
  {g h : Space X → Form (Space X)}

namespace Correction
variable (k : Correction A δ p)
include k

variable {I : Type*} [Fintype I] [FiniteDimensional ℝ X]
  {β γ : Space X → X}

theorem isometry (a : Frame (Space X) I)
    (J : Space X ≃L[ℝ] Space X) (j : J.toContinuousLinearMap = fderiv ℝ F p)
    (u : ContDiffAt ℝ 2 F p) (v : ContDiffAt ℝ 2 g (F p))
    (s : ∀ᶠ t in 𝓝 p, ∀ x y, g (F t) x y = g (F t) y x)
    (w : ContDiffAt ℝ 2 h p) (r : ContDiffAt ℝ 2 γ p)
    (n : Pencil.Positive (Mount.coat γ h p)) (d : ∀ t, β t + A t (δ (q t)) = γ t)
    (e : Pullback F g (Mount.coat β h) p) :
    ∃ c : Change (Space X), c.J = J ∧ c.Pulls (spatial g (F p))
      ((Foliation.drift γ p).coord (spatial h p)) := by
  have b : Basic F (adjust A δ) g (Mount.coat γ h) p := by
    refine ⟨u,smooth_adjust k.coefficient k.phase,v,Mount.smooth r w,n,s,?_⟩
    filter_upwards [e] with t q₀ x y
    have l := q₀ (adjust A δ t x) (adjust A δ t y)
    rw [Mount.coat_apply,adjust,shear_comp,shear_comp,d] at l
    exact l
  rw [← Mount.spatial_coat r w]
  exact ⟨_,rfl,(k.adapted b).pulls a J j⟩

end Correction

end Ricci5.Coframe
