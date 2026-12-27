import Ricci5.KummerRenderDescription

/-! # An adapted covariant metric and the associated cycle data on a chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Render

open Kummer.Residual Kummer.AxisHeat Balance
open HeatJet (code symbol Square)
open AtlasHeat (ds Coeff Second)
open Upgrade (slide)
variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [Fintype I]

structure Chart (X I : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  frame : Frame (Space X) Ix
  ξ : I → Field
  R : I → Y → Data (Space X) X
  ref : Y → Data (Space X) (Form (Space X))
  g : Y → Data (Space X) (Form (Space X))
  D : Inverse X
  B : Inverse X
  u : Y → Space X
  L : Y → Lin (Space X) (Space X)

namespace Chart
variable (C : Chart X I)

def Q := law C.frame C.B C.R C.ξ

def Z := vector C.frame C.R
def M := entries C.frame C.B
def P (T : ℝ) := pulse T C.R C.ξ
def drift (T : ℝ) := velocity C.frame (C.P T) C.u C.ref C.D C.B
def op (T : ℝ) (z : Y) (x y : Space X) :=
  let p := C.P T z
  p.spatial.operator C.frame 1 (spatial (C.ref z)) (C.D z) (spatial (C.g z)) (C.B z) (C.g z).t
    (p.spatial.twist p.temporal p.motion p.motionD) p.motion p.motionD (C.u z) (C.L z) x y

structure Regular (T α : ℝ) (z : Y) : Prop where
  direction : Axial C.frame
  axes : Axes C.ξ
  cycle : ∀ i, Material C.frame (C.R i) z
  symmetric : ∀ i x y, (C.R i z).dd x y = (C.R i z).dd y x
  reference : Material C.frame C.ref z
  material : Material C.frame C.g z
  refMetric : (spatial (C.ref z)).Metric (C.D z)
  metric : (spatial (C.g z)).Metric (C.B z)
  advect : ∀ i, HasDerivAt (fun t => C.u (slide i t z)) (C.L z (C.frame.e i)) 0
  coeff : ∀ i j, Second T α (element C.frame C.g i j) z
  phase : ∀ i, Second T α (C.ξ i) z
  lift : ∀ i j, Second T α (C.Z i j) z
  dual : ∀ i j, Second T α (C.M i j) z
  rate : ∀ i, AtlasHeat.First T α (C.drift T i) z

end Chart

end Ricci5.Render
