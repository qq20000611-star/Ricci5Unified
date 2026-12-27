import Ricci5.KummerCapReadMoments

/-! # Absolute convergence for a Hölder source on any time slice -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapRead

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open Kummer.Residual (Form)
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {T α S t r s : ℝ} {z y : Y} {x : E} {p q i j : C2}
  {a a' : Arc} {b b' : Tip} {d d' : Bool} {c : J}

open SliceHeat
variable {ι : Type} {L : Prefixes ι T} {f : ι → Field}
  {A : Form C2} {M : ℝ}

variable [FlatShape] {H : ι → View} {D : ι → Data} {U : Tensor}
  {W : ι → Tensor} {F : View} {R : Data}

open Kummer.PeriodFrame (magnitude)
open ALE (Spin)
variable {P₀ : BaseMetric.Path}

open Recenter (Family Plane)
open BoltFrame (Match material)
variable {u : Plane}

namespace Source
variable (h : Source T S α P₀ U)
include h

theorem admits (b : Tip) (m : t ∈ Icc 0 T) (r : ℝ) :
    VolumeRead.Admissible (area P₀ t r) (material (field S b U t r)) := by
  have c : ContinuousData T (views U) := h.estimates.cont h.fraction ()
  have v := (model h.fit T b U).eligible c le_rfl m (overlap h.fit b U t r)
  exact fun w => v.int (h.family.band _ _).pos (h.family.small _ _)
    (Transverse.profile (VolumeRead.Profile.first w))

theorem pick_cont (b : Tip) (i : Fin 3) :
    ContinuousOn (fun u : Plane => Recenter.pick (P₀ u.1 (Circle.exp u.2))
      (material (field S b U u.1 u.2)) i) (strip T) := by
  intro u m
  have e := ((h.pick b (z:=hold u) m.1 i).cont h.fraction).comp
    (f:=hold) hold_cont.continuousWithinAt
    (show MapsTo hold (strip T) (slab T) from fun _ e => e.1)
  simpa only [Transverse.measure,Function.comp_def,lift,BaseMetric.period,hold,height,
    flat.symm_apply_apply] using! e

end Source

end Ricci5.CapRead
