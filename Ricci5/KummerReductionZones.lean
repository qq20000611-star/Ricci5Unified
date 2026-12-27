import Ricci5.KummerReductionModel
import Ricci5.KummerShelterGain
import Ricci5.KummerBearingStill

/-! # Verified residual models on the core, rotating shell and far region -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reduction

set_option synthInstance.maxSize 6000
open Kummer Kummer.CanonicalForm Kummer.Residual Kummer.AxisHeat
open Pencil
open Canvas (Room)
open Parametrix AtlasHeat Upgrade Cylinder Tracking
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : D} {T α : ℝ} {z : Y} {p : Ultrafilter ℕ} {δ ε g r : ℕ → ℝ}
  {F : ℕ → Y → D} {V : ℕ → Y → Jet Room} {h : Jet Room}

variable {M : Model D}

variable [FlatShape]

abbrev Core := Stroke × C2
def cap (d : Bool) : Model Core :=
  axial (fun _ => Meridian.patch d) Prod.fst Prod.snd (fun p => p.2^2)

def annulus : Model Shelter.Label :=
  axial Shelter.cell Shelter.data Shelter.location (fun p => p.2^2*p.1.2^2)

def outer : Model Bearing.Point :=
  ⟨fun p => (Bearing.cell p).input (Bearing.data p) (Bearing.location p),fun p => p.2^2⟩

theorem cap_ready {x : Core} (m : Mark.Band x.1.value) (d : Bool) : Ready (cap d) x := by
  apply axial_quiet
  · have j := Meridian.patch_sound m x.2 d
    exact ⟨j.regular.moving x,contDiffAt_fst,contDiffAt_snd,j⟩
  filter_upwards [continuousAt_fst.fst.tendsto.eventually m.nearby] with t l
  exact ⟨Meridian.patch_sound l _ _,Still.affine l _ _⟩

theorem ring_ready {x : Shelter.Label} (m : Shelter.Allowed x.1) : Ready annulus x :=
  axial_ready (Shelter.germ m) (Shelter.gain m)

theorem outer_ready {x : Bearing.Point} (m : 0 < Kummer.CapMetric.flatNorm x.2.2) :
    Ready outer x := by
  have j := Bearing.germ m
  exact ⟨Sheet.Moving.input_smooth j.family j.stroke j.place,
    j.sound.positive_base,fun _ _ _ _ => Bearing.linear_zero _ _ _ _ _ _,Bearing.gain m⟩

end Ricci5.Reduction
