import Ricci5.KummerCliffAssembly
import Ricci5.KummerCliffNormalTwist
import Ricci5.KummerCliffTangential

/-! # Curvature blow-up in the welded atlas

At the event angle `L.z`, rescale the induced metric at the centre of
an affine cap. Its horizontal curvature two-form has limiting Plücker
value `-4`. By Gauss, bounded ambient curvature would force the same
limit to vanish, since the contribution from a hypersurface's second
fundamental form is decomposable at each time.
-/

noncomputable section
namespace Ricci5.Cliff

open Kummer

theorem escape [FlatShape] {L : Kummer.Main.Setup} {l : ℝ}
    (s₀ : Nonlinear.Solution L l) :
    World.Escape (Weld.atlas s₀).atlas (Epoch.stop L) := by
  obtain ⟨t,d⟩ := (late L).exists
  have b := phase_band s₀ d
  have h := spin_band b
  have w := spin_mag b
  refine singular (central_window s₀)
    ((late L).mono fun _ u => mass_pos s₀ u) (scale_limit s₀)
    ((late L).mono fun _ u => regular_slice s₀ u)
    (convergence s₀ h w) (definite h 0) ?_
  rw [plucker_value h w]
  norm_num

end Ricci5.Cliff
