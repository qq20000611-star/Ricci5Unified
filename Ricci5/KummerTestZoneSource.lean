import Ricci5.KummerTestZoneRight

/-! # Removal of all sixteen triples preserves Hölder regularity on the full strip -/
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

theorem forcing (s : Fits S) (h : Ready S T α P₀) (k : Fraction α) (p : 0 < T)
    (v : CapWrite.Bounded (single T p.le) α (fun _ => H₀)) :
    Forcing T α (send s P₀ H₀) := by
  intro a z m u c
  exact single_local p.le (CapWrite.transfer (L:=single T p.le) (D:=fun _ => send s P₀ H₀)
    s k (CapWrite.active_bound s h k v) m u c)

theorem valid (s : Fits S) (h : Ready S T α P₀) (d : CapRead.Source T S α P₀ F) :
    CapRead.Source T S α P₀ (send s P₀ (read S P₀ F)) :=
  ⟨h.toThin,s,d.pos,d.fraction,forcing s h d.fraction d.pos (profile d)⟩

theorem annihilate (s : Fits S) (h : Ready S T α P₀) (d : CapRead.Source T S α P₀ F) :
    Orthogonal S T P₀ (erase s P₀ F) := by
  intro t m b y
  rw [erase,difference d (valid s h d) m,insertion s h,sub_self]

theorem sub_forcing (u : Forcing T α U) (v : Forcing T α W) : Forcing T α (U-W) := by
  intro a z m l c
  have e : a.take (U-W) c = fun y => a.take U c y - a.take W c y := by
    funext y
    simp only [Site.take,Pi.sub_apply,map_sub]
  rw [e]
  exact (u a z m l c).sub (v a z m l c)

theorem admissible (s : Fits S) (h : Ready S T α P₀) (d : CapRead.Source T S α P₀ F) :
    Forcing T α (erase s P₀ F) := sub_forcing d.forcing (valid s h d).forcing

end Ricci5.TestZone
