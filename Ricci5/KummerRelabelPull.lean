import Ricci5.KummerRelabelField
import Ricci5.KummerRelabelDual
import Ricci5.KummerSpatialNatural
import Ricci5.KummerB4Pullback
import Ricci5.KummerMarkComponents
import Ricci5.KummerSpatialJacobian

/-! # Second-order pullback along maps to another space -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Relabel

open Kummer.Residual
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {g r : Jet V} {h s : Jet X} {A : X ≃L[ℝ] V} {b : Sharp V} {d : Sharp X}
  {ι : Type*} [Fintype ι]

def read (φ : X → V) (f : V → Form V) (x : X) : Form X :=
  (f (φ x)).bilinearComp (fderiv ℝ φ x) (fderiv ℝ φ x)

variable {φ : X → V} {x : X} {f : V → Form V} {t : X → Form X}

omit [FiniteDimensional ℝ V] in
theorem read_smooth (c : ContDiffAt ℝ 3 φ x) (m : ContDiffAt ℝ 2 f (φ x)) :
    ContDiffAt ℝ 2 (read φ f) x := by
  have e : ContDiffAt ℝ 2 (fderiv ℝ φ) x := c.fderiv_right (by norm_num)
  have u := m.comp x (c.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))
  apply Mark.linear_smooth
  intro y
  apply Mark.linear_smooth
  intro z
  exact (u.clm_apply (e.clm_apply contDiffAt_const)).clm_apply (e.clm_apply contDiffAt_const)

theorem pull (A : X ≃L[ℝ] V) (c : ContDiffAt ℝ 3 φ x) (e : t =ᶠ[𝓝 x] read φ f) :
    Pullback (A.symm ∘ φ) (field A f) t x := by
  filter_upwards [c.eventually (by simp),e] with z m h
  intro y w
  rw [h,field,fderiv_comp _ A.symm.differentiableAt (m.differentiableAt (by norm_num))]
  simp only [Function.comp_apply,twist_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.fderiv,ContinuousLinearEquiv.coe_coe,A.apply_symm_apply]
  rfl

end Ricci5.Relabel
