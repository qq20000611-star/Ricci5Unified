import Ricci5.KummerPatchPoint
import Ricci5.KummerCenterOnto
import Ricci5.KummerCenterLocal
import Ricci5.KummerPatchReadings

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A patch reading at an interior point factors linearly through
the center reading at the corresponding point of the surface. -/
noncomputable section
open Function Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

private theorem factor_reading (C L : OneForm →ₗ[ℝ] E)
    (onto : Surjective C) (same : ∀ f g, C f = C g → L f = L g) :
    ∃ T : E →ₗ[ℝ] E, ∀ f, L f = T (C f) := by
  obtain ⟨S,right⟩ := C.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  exact ⟨L.comp S,fun f => same f (S (C f)) (LinearMap.congr_fun right (C f)).symm⟩

theorem patch_transition {P : BackgroundScale} {p : Resolved → SchauderPatch} {δ : ℝ}
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (ν : ℝ) (y : Resolved) {x : E}
    (hx : x ∈ ball (p y).center δ) :
    ∃ (z : Resolved) (T : E →ₗ[ℝ] E), ∀ f : OneForm,
      (p y).read P ν f x = T ((p z).read P ν f (p z).center) := by
  obtain ⟨z,hz⟩ := patch_point (valid y) ν hx
  let read (A : SchauderPatch) (q : E) : OneForm →ₗ[ℝ] E :=
    (LinearMap.proj q : (E → E) →ₗ[ℝ] E).comp (patchReadLinear P A ν)
  refine ⟨z,factor_reading (read (p z) (p z).center) (read (p y) x)
    (center_read_onto (valid z) hd ν) ?_⟩
  intro f g h
  exact hz f g ((patch_read_center_iff (valid z) hd ν f g).mp h)

end Ricci5.Kummer.RealGeometry
