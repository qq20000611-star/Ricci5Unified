import Ricci5.KummerTestZoneSource

/-! # The compact projection commutes with the entire symmetry group -/
set_option maxHeartbeats 900000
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

theorem reads_action (s : Fits S) (h : Ready S T α P₀) (g : G) (F : Tensor) :
    read S P₀ (act g F) = CapWrite.transport g (read S P₀ F) := by
  funext b t y
  obtain ⟨r,rfl⟩ : ∃ r, Circle.exp r = y := ⟨_,Circle.exp_arg _⟩
  have e : mirror g (Circle.exp r) = Circle.exp (angle g r) := by
    by_cases k : g.toAdd.2 = 0 <;> simp [angle,mirror,k,Circle.exp_neg]
  have d : P₀ t (Circle.exp (angle g r)) = P₀ t (Circle.exp r) := by
    rw [←e]
    by_cases k : g.toAdd.2 = 0 <;> simp [mirror,k,h.even]
  rw [CapWrite.transport,e,at_exp s,at_exp s,d,CapRead.action s]

theorem erase_action (s : Fits S) (h : Ready S T α P₀) (g : G) (F : Tensor) :
    act g (erase s P₀ F) = erase s P₀ (act g F) := by
  rw [erase,erase,map_sub,CapWrite.action s h,reads_action s h]

theorem symmetric (s : Fits S) (h : Ready S T α P₀) (e : ProductAtlas.Symmetric F) :
    ProductAtlas.Symmetric (erase s P₀ F) := by
  intro g
  rw [erase_action s h,e g]

theorem actual (s : Fits S) (h : Ready S T α P₀) (d : CapRead.Source T S α P₀ F)
    (g : ProductAtlas.Symmetric F) :
    ∃ U : Tensor, ProductAtlas.Symmetric U ∧ (∀ x, U (0,x) = 0) ∧ RegularField T α U ∧
      Evolves T (BaseMetric.reference s P₀) (erase s P₀ F + reaction s P₀ T U) U :=
  CapWrite.heat s h d.fraction d.pos _ (admissible s h d) (symmetric s h g)

end Ricci5.TestZone
