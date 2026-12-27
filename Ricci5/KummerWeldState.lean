import Ricci5.KummerEpochPhysical

/-! # The two covariant metric jets and vector field of a law -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Weld

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback up Shift Change Dual christ)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Stroke Input Positive)

open Canvas (Room frame decode encode sample point sectionAt plate output)
open AxialFamily (patch fits)
variable [FlatShape] {A : Site} {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Pencil.Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

open Kummer.Main
open Nonlinear (Solution)
open Outside (duration duration_pos)
open Panel (Stage)
variable {L : Kummer.Main.Setup} {l : ℝ} {P : FiveManifold} {i : Ix}

open Epoch (stop region line perturb law chart)
open Balance (co components traceConn)
open Channel (Law)
variable {B : Site} {v : Room} {C : Change Room} {D₀ D₁ : Law} {y₀ : Y}

structure State where
  g : Jet Room
  B : Sharp Room
  f : Jet Room
  D : Sharp Room
  v : Room

namespace State
variable (G K₀ : State)

def speed := G.v - traceConn frame G.B G.f G.D

structure Reads (a : Law) (z : Y) : Prop where
  actual : G.g.Metric G.B
  background : G.f.Metric G.D
  matrix : (fun i j => a.m i j z) = co frame G.B
  vector : (fun i => a.b i z) = components frame G.speed

structure Carries (c : Change Room) : Prop where
  actual : c.Pulls K₀.g G.g
  reference : c.Pulls K₀.f G.f
  field : c.J G.v = K₀.v

end State

def realize (G : Input C2) (h : Jet Room) : State :=
  ⟨G.shift.coord (G.base + h),G.shift.sharp (G.inv h),G.shift.coord G.base,
   G.shift.sharp G.ref,up G.motion⟩

def state (s₀ : Solution L l) (A : Site) (z : Y) :=
  realize (Epoch.input s₀ A z) (sample (perturb s₀ A) z)

theorem reads (s₀ : Solution L l) (m : z ∈ region L A) :
    (state s₀ A z).Reads (law s₀ A) z := by
  have d := Epoch.physical (chart s₀ A) m.1
    (((Epoch.interior L A).openSet.eventually_mem m).mono fun _ k => Epoch.chart_regular s₀ k)
  have r := (Epoch.ready s₀ m).sound.regular
  dsimp only at d
  rw [Epoch.pulse s₀ m,Pencil.Sheet.shear_eq r,Pencil.Sheet.velocity] at d
  have u := (Epoch.ready s₀ m).valid
  have e : (chart s₀ A).u z = 0 := rfl
  rw [e,add_zero] at d
  exact ⟨d.1,(Epoch.input s₀ A z).shift.coord_metric u.shear u.metric,d.2.1,d.2.2⟩

end Ricci5.Weld
