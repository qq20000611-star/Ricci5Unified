import Ricci5.KummerCapReadAxial
import Ricci5.KummerSliceHeatFinite

/-! # The cap readings of arbitrary Hölder data are Hölder, up to both time endpoints -/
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

structure Source (T S α : ℝ) (P₀ : BaseMetric.Path) (U : Tensor) : Prop where
  family : Transverse.Thin T α P₀
  fit : Collar.Fits S
  pos : 0 < T
  fraction : Fraction α
  forcing : Forcing T α U

theorem Regular.source (h : Regular T S α P₀ U) : Source T S α P₀ U :=
  ⟨h.family,h.fit,h.pos,h.fraction,fun a z m k c => (h.strong a z m k c).value.zero⟩

namespace Source
variable (h : Source T S α P₀ U)
include h

theorem estimates : Estimates (single T h.pos.le) α (fun _ => views U) :=
  fun a z m k c => uniform_single h.pos.le (h.forcing a z m k c)

theorem tested (b : Tip) (m : z ∈ slab T) :
    Transverse.Tested (single T h.pos.le) α (Transverse.size P₀)
      (fun _ => lift (field S b U)) z :=
  h.estimates.tested h.family h.fit h.fraction h.pos m
    (fun _ => model h.fit T b U) (fun _ t _ => overlap h.fit b U t)

theorem measure (b : Tip) (m : z ∈ slab T) (i : Fin 3) :
    Local T α (fun y => Recenter.measure (Transverse.size P₀ y)
      (material (lift (field S b U) y)) i) z :=
  single_local h.pos.le ((h.tested b m).read (Transverse.profile
    (VolumeRead.Profile.first (ALE.testAxis i))))

theorem pick (b : Tip) (m : z ∈ slab T) (i : Fin 3) :
    Local T α (fun y => Transverse.measure P₀ (lift (field S b U)) y i) z :=
  single_local h.pos.le (Transverse.measure_bound h.family h.fraction m (h.tested b m) i)

end Source

end Ricci5.CapRead
