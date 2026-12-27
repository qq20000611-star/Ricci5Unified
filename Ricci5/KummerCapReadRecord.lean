import Ricci5.KummerCapWriteFamily
import Ricci5.KummerRecenterPreservation

/-! # The moving area and the true spatial, time and angle derivatives in one family -/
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

def record (P₀ : BaseMetric.Path) (T S : ℝ) (U : Tensor) (b : Tip) : Recenter.Family where
  phase p := P₀ p.1 (Circle.exp p.2)
  t p := derivWithin (fun s => area P₀ s p.2) (Icc 0 T) p.1
  z p := deriv (area P₀ p.1) p.2
  zz p := deriv (deriv (area P₀ p.1)) p.2
  field p := material (field S b U p.1 p.2)
  time p := material (dtField T (field S b U) p.1 p.2)
  axial p := material (slope (field S b U) p.1 p.2)
  second p := material (slope (slope (field S b U)) p.1 p.2)

theorem record_side (m : Collar.Fits S) (P₀ : BaseMetric.Path) (T : ℝ)
    (U : Tensor) (b : Tip) (t r : ℝ) :
    (record P₀ T S U b).side (t,r) = moment P₀ T S U b t (Circle.exp r) :=
  (moment_exp m _ _ _ _ _ _).symm

structure Regular (T S α : ℝ) (P₀ : BaseMetric.Path) (U : Tensor) : Prop where
  family : Transverse.Thin T α P₀
  fit : Collar.Fits S
  pos : 0 < T
  fraction : Fraction α
  strong : RegularField T α U

namespace Regular
variable (h : Regular T S α P₀ U)
include h

theorem initial : Good T U := good h.strong h.fraction
theorem time : Temporal T (views U) :=
  fun a z m l c => ((h.strong a z m l c).smooth.self_of_nhdsWithin l).time
theorem second : Spatial T (axial (views U)) :=
  fun a z m l c => ((h.strong a z m l c).space 0).near.self_of_nhdsWithin l
theorem ct : ContinuousData T (temporal T (views U)) :=
  fun a z m l c => (h.strong a z m l c).time.cont h.fraction
theorem cz : ContinuousData T (axial (axial (views U))) :=
  fun a z m l c => (((h.strong a z m l c).space 0).one 0).cont h.fraction

end Regular

end Ricci5.CapRead
