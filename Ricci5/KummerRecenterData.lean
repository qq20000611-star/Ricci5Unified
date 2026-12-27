import Ricci5.KummerRecenterCommutator

/-! # Fixed material tensor fields and actual derivatives along time and the axis -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.Recenter

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open VolumeRead CapTest Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

open ALE (Spin fromEuler eulerJac inBasis)
open Spatial (form unit)
variable {Q T : Space4 → Mat4} {b : ℝ}

open Kummer.Residual
open ALE (Spin radius)
open Kummer.PeriodFrame (magnitude lift)
variable {I : Type*} [Fintype I] {ξ : Frame Space4 I}
  {α : Spin} {bt bz bzz : ℝ} {W₀ Wt Wz Wzz F : Space4 → Mat4}

abbrev Plane := ℝ × ℝ
abbrev Slice := Space4 → Mat4
abbrev Scalar := Plane → ℝ

structure Family where
  phase : Plane → Spin
  t : Scalar
  z : Scalar
  zz : Scalar
  field : Plane → Slice
  time : Plane → Slice
  axial : Plane → Slice
  second : Plane → Slice

namespace Family
variable (K : Family)

def area (p : Plane) := magnitude (K.phase p)
def moment (i : Fin 3) (p : Plane) := measure (K.area p) (K.field p) i
def side (p : Plane) := drift (K.phase p) (K.t p) (K.z p) (K.zz p) (K.field p) (K.axial p)
def interior (ξ : Frame Space4 I) (p : Plane) :=
  heat ξ (K.area p) (K.field p) (K.time p) (K.second p)
def corrected (ξ : Frame Space4 I) (p : Plane) :=
  K.interior ξ p - ALE.inject (K.phase p) (-K.side p)
def rate (p : Plane) (i : Fin 3) :=
  let L := Profile.first (ALE.testAxis i)
  pull L (K.area p) (K.time p) + K.t p / K.area p * pull L.step (K.area p) (K.field p)
def twice (p : Plane) (i : Fin 3) :=
  VolumeRead.second (Profile.first (ALE.testAxis i)) (K.area p) (K.z p) (K.zz p)
    (K.field p) (K.axial p) (K.second p)

structure Regular (K : Family) (p : Plane) : Prop where
  small : Small (K.phase p)
  deck : Deck (radius (K.phase p)) (K.field p)
  time : ∃ D, ∀ᶠ s in 𝓝 p.1, State (fun t => K.area (t,p.2)) (fun t => K.t (t,p.2))
    (fun t => K.field (t,p.2)) (fun t => K.time (t,p.2)) D s
  space : ∃ D, Curve (fun z => K.area (p.1,z)) (fun z => K.z (p.1,z))
    (fun z => K.field (p.1,z)) (fun z => K.axial (p.1,z)) (fun z => K.second (p.1,z))
    D (K.zz p) p.2

end Family

end Ricci5.Recenter
