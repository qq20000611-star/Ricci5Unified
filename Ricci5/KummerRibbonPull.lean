import Ricci5.KummerRibbonRaw

/-! # The varying spatial change of variables intertwines the physical metrics -/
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
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ W]

namespace Covers
variable (a : Covers H K ψ (u.value,x))
include a

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ W] in
theorem walk_smooth : ContDiffAt ℝ 3 (walk ψ u) (0,x) :=
  (contDiffAt_fst.prodMk (Pencil.smooth a.smooth)).of_le (by simp)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ W] in
theorem along_shear (y : Space X) :
    fderiv ℝ (walk ψ u) (0,x) ((H.shear u x).J y) =
      (K.shear u (ψ (u.value,x))).J (ferry ψ (u.value,x) y) := by
  have s := shear_d (z:=(0,x)) (u:=u) (ψ:=ψ) (H:=H) (K:=K)
    (by simpa only [phase_zero] using a.smooth.differentiableAt (by simp))
    (by rw [phase_zero]; exact a.lift.self_of_nhds) ((H.shear u x).J y)
  rw [phase_zero,walk_centre] at s
  apply (K.shear u (ψ (u.value,x))).J.symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact s.trans (congrArg (ferry ψ (u.value,x)) ((H.shear u x).shear_J y))

theorem raw_pull : raw H u =ᶠ[𝓝 (0,x)] Relabel.read (walk ψ u) (raw K u) := by
  have t : Tendsto (phase u) (𝓝 (0,x)) (𝓝 (u.value,x)) := by
    simpa using ((phase_smooth u).continuous.tendsto (0,x))
  filter_upwards [t.eventually a.metric,t.eventually a.lift,
    t.eventually ((a.smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp))] with z l k i
  apply ContinuousLinearMap.ext; intro y
  apply ContinuousLinearMap.ext; intro w
  change raw H u z y w = raw K u (walk ψ u z) (fderiv ℝ (walk ψ u) z y)
    (fderiv ℝ (walk ψ u) z w)
  simp only [raw,Mount.coat_apply,shear_d (i.differentiableAt (by simp)) k]
  change H.product (phase u z) _ _ = K.product (pad ψ (phase u z)) _ _
  rw [Sheet.product,block_apply,l,Sheet.product,block_apply]
  rfl

end Covers

end Ricci5.Ribbon
