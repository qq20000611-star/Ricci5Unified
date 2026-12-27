import Ricci5.KummerTestZoneHeat

/-! # The actual source projection and its exact kernel -/
set_option maxHeartbeats 180000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.TestZone

open EguchiHanson EguchiHanson.PeriodForm MeasureTheory
open EguchiHanson.AngularForms.FrameJet
open Kummer
open Kummer.PeriodFrame (magnitude)
open ALE (Spin rad)
open Recenter VolumeRead
variable {v : Spin} {Q H : Slice} {x : Space4} {m : ℝ}

open Kummer.AxisHeat ProductAtlas
open CapRead (record strip)
open Kummer.Residual (Frame)
variable {I : Type*} [Fintype I] {ξ : Frame Space4 I} [FlatShape]
  {U W F : Tensor} {T α S t r : ℝ} {b : Tip} {P₀ : BaseMetric.Path}

open CapWrite (Ready send reaction)
open BoltFrame (material)
open Collar (Fits)
open AtlasHeat Parametrix SliceHeat
variable {H₀ : Tip → BaseMetric.Path} {y : Circle} {D : Tensor}

def read (S : ℝ) (P₀ : BaseMetric.Path) (F : Tensor) (b : Tip) (t : ℝ) (y : Circle) :=
  Recenter.pick (P₀ t y) (material (CapRead.field S b F t (y:ℂ).arg))

def Orthogonal (S T : ℝ) (P₀ : BaseMetric.Path) (U : Tensor) :=
  ∀ t ∈ Icc 0 T, ∀ b y, read S P₀ U b t y = 0

def erase (s : Fits S) (P₀ : BaseMetric.Path) (F : Tensor) :=
  F - send s P₀ (read S P₀ F)

theorem at_exp (s : Fits S) (P₀ : BaseMetric.Path) (F : Tensor) (b : Tip) (t r : ℝ) :
    read S P₀ F b t (Circle.exp r) =
      Recenter.pick (P₀ t (Circle.exp r)) (material (CapRead.field S b F t r)) := by
  rw [read,CapRead.circle s b F t (Circle.exp_arg _)]

theorem vanishes (frm : Kummer.Residual.Frame Space4 I) (h : CapRead.Regular T S α P₀ U) (z : ∀ x, U (0,x) = 0)
    (e : ∀ b : Tip, ∀ t ∈ Ioo 0 T, ∀ r : ℝ, Recenter.pick (P₀ t (Circle.exp r))
      (Recenter.Family.corrected (I:=I) (CapRead.record P₀ T S U b) frm (t,r)) = 0) :
    Orthogonal S T P₀ U := by
  intro t m b y
  obtain ⟨r,rfl⟩ : ∃ r, Circle.exp r = y := ⟨_,Circle.exp_arg _⟩
  refine (at_exp h.fit P₀ U b t r).trans ?_
  rw [Recenter.pick]
  have l (i : Fin 3) : (record P₀ T S U b).moment i (t,r) = 0 :=
    TestZone.zero (ξ:=frm) (b:=b) h z (e b) i (show (t,r) ∈ strip T from ⟨m,mem_univ _⟩)
  have k : Recenter.measure (magnitude (P₀ t (Circle.exp r))) (material (CapRead.field S b U t r)) = 0 := by
    funext i
    exact l i
  rw [k,rotate_zero]

end Ricci5.TestZone
