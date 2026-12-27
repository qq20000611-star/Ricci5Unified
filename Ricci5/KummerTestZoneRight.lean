import Ricci5.KummerTestZoneProbe

/-! # The global cap projection is split by the compact tensor insertion -/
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

theorem insertion (s : Fits S) (h : Ready S T α P₀) (H₀ : Tip → BaseMetric.Path)
    (b : Tip) (t : ℝ) (y : Circle) : read S P₀ (send s P₀ H₀) b t y = H₀ b t y := by
  obtain ⟨r,rfl⟩ : ∃ r, Circle.exp r = y := ⟨_,Circle.exp_arg _⟩
  rw [at_exp s]
  have e : Recenter.Small (P₀ t (Circle.exp r)) := ⟨(h.band _ _).1,h.small _ _⟩
  refine (pick_eq e.regular.positive ?_).trans (e.injection _)
  exact fun _ m => CapWrite.exact_insertion s H₀ b (h.atTime _ _) m.1

theorem difference (d : CapRead.Source T S α P₀ F) (g : CapRead.Source T S α P₀ D)
    (m : t ∈ Icc 0 T) (b : Tip) (y : Circle) :
    read S P₀ (F-D) b t y = read S P₀ F b t y - read S P₀ D b t y := by
  obtain ⟨r,rfl⟩ : ∃ r, Circle.exp r = y := ⟨_,Circle.exp_arg _⟩
  rw [at_exp d.fit,at_exp d.fit,at_exp d.fit,CapRead.sub_field,Transverse.material_sub]
  exact pick_minus _ (d.admits b m r) (g.admits b m r)

theorem profile (h : CapRead.Source T S α P₀ F) :
    CapWrite.Bounded (single T h.pos.le) α (fun _ => read S P₀ F) := by
  intro z m b i
  refine (uniform_single h.pos.le (h.pick b m i)).congr ?_
  exact Eventually.of_forall fun y _ => congrFun (at_exp h.fit P₀ F b y.1 (BaseMetric.height y.2)).symm i

end Ricci5.TestZone
