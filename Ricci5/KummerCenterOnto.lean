import Ricci5.KummerPatchReadings
import Ricci5.KummerCenterLocal

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Surjectivity of the center reading. The background frames realize
any pair of complex coefficients as a one-form, with no smoothness
requirement on the choice of frames. -/
noncomputable section
open Function
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight HodgeAffine EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

private def frameFormLinear (P : BackgroundScale) : C2 →ₗ[ℝ] OneForm where
  toFun w y := (covMap w).comp (P.frame y).components.toContinuousLinearMap
  map_add' w v := by
    funext y
    apply ContinuousLinearMap.ext
    intro x
    let z := (P.frame y).components x
    change covPair (w + v) z = covPair w z + covPair v z
    simp [covPair]
    ring
  map_smul' t w := by
    funext y
    apply ContinuousLinearMap.ext
    intro x
    let z := (P.frame y).components x
    change covPair (t • w) z = t • covPair w z
    simp [covPair, Complex.real_smul]
    ring

private theorem frameForm_injective (P : BackgroundScale) (y : Resolved) {w v : C2}
    (h : frameFormLinear P w y = frameFormLinear P v y) : w = v := by
  have ev (z : C2) : covPair w z = covPair v z := by
    obtain ⟨x, rfl⟩ := (P.frame y).components.surjective z
    exact congrArg (fun a : SurfaceTangent y →L[ℂ] ℂ => a x) h
  exact Prod.ext (by simpa [covPair] using ev (1,0)) (by simpa [covPair] using ev (0,1))

theorem center_read_onto {P : BackgroundScale} {A : SchauderPatch}
    {y : Resolved} {δ : ℝ} (valid : A.valid P y δ) (hd : 0 < δ)
    (ν : ℝ) (z : E) : ∃ f : OneForm, A.read P ν f A.center = z := by
  let T : E →ₗ[ℝ] OneForm := (frameFormLinear P).comp coord.symm.toLinearEquiv.toLinearMap
  let ev : (E → E) →ₗ[ℝ] E := LinearMap.proj A.center
  let L := ev.comp ((patchReadLinear P A ν).comp T)
  have inj : Injective L := by
    intro w v eq
    have atY := (patch_read_center_iff valid hd ν (T w) (T v)).mp eq
    apply coord.symm.injective
    exact frameForm_injective P y atY
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective (f := L)).mp inj z
  exact ⟨T w, hw⟩

end Ricci5.Kummer.RealGeometry
