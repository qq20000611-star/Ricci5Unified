import Ricci5.KummerStillQuiet
import Ricci5.KummerMeridianPoint

/-! # Vanishing on the radial chart and transfer to affine coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Still

open Kummer Kummer.Residual Kummer.PeriodFrame Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open ALE (Spin)
open EguchiHanson EguchiHanson.AngularForms
open Pencil
variable [FlatShape] {u : Stroke} {x : Space4} {ξ : Spin}
    {p : C2} {d : Bool}

open Meridian

omit [FlatShape] in
theorem radial_quiet (h : Mark.Band ξ) (m : x ∈ chart 0) :
    Quiet radial (Spatial.standard 4).axial ξ x := by
  constructor
  · have g := Spatial.regular_raw h.pos m
    exact free radial ξ x _ g.smooth g.metric (Spatial.radial_model h.pos m _ 0).flat
  intro u e k y
  subst ξ
  rw [mixed h m,(silent radial x k).2.2,map_zero]
  rfl

theorem polar_onto (h : Mark.Band ξ) (m : x ∈ chart 0) :
    Function.Surjective (Ribbon.push polar (ξ,x)) := by
  let A := BoltFrame.encode
  let Q := A.toContinuousLinearMap.comp (fderiv ℝ (BoltFrame.point false) x)
  let E := Spatial.equiv Q (A.injective.comp (EndLocal.tangent_inj h m))
  intro y
  obtain ⟨z,k⟩ := E.surjective (A y)
  exact ⟨z, by rw [polar_push m]; exact A.injective k⟩

theorem chart_quiet (h : Mark.Band ξ) (m : x ∈ chart 0) :
    Quiet (patch false) Canvas.frame ξ (BoltFrame.point false x) :=
  (radial_quiet h m).descend (covers h m) (sound h m) (patch_sound h _ _)
    BoltFrame.encode.symm _ (polar_onto h m)

end Ricci5.Still
