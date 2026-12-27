import Ricci5.KummerSchauderPatch
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A smooth real chart parameter with invertible differential has a
local inverse through its prescribed center, with three derivatives
available for pulling back covector equations. -/
open Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm Schauder

theorem site_inverse {φ : E → C2} {x : E} (sm : ContDiffAt ℝ (⊤ : ℕ∞) φ x)
    (bij : Function.Bijective (fderiv ℝ φ x)) :
    ∃ F : C2 → E, F (φ x) = x ∧ ContDiffAt ℝ 3 F (φ x) ∧
      (∀ᶠ w in 𝓝 (φ x), φ (F w) = w) := by
  let D := (LinearEquiv.ofBijective (fderiv ℝ φ x).toLinearMap bij).toContinuousLinearEquiv
  have h : ContDiffAt ℝ 3 φ x := sm.of_le (by simp)
  have nz : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
  have d : HasFDerivAt φ (D : E →L[ℝ] C2) x := (h.differentiableAt nz).hasFDerivAt
  let e := h.toOpenPartialHomeomorph φ d nz
  have mem : φ x ∈ e.target := h.image_mem_toOpenPartialHomeomorph_target d nz
  refine ⟨h.localInverse d nz, h.localInverse_apply_image d nz, h.to_localInverse d nz, ?_⟩
  filter_upwards [e.open_target.mem_nhds mem] with w hw
  exact e.right_inv hw

end Ricci5.Kummer.RealGeometry
