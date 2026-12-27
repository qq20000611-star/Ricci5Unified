import Ricci5.KummerCapLensCompact
import Ricci5.KummerCapLensConverge

/-! # Finiteness on the entire compact family, with all tips and both charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLens

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix Upgrade
open CapRead (realPoint site place entry)
open BaseMetric (lateral height)
variable [FlatShape] {b : Tip} {d : Bool} {p q : C2} {U W : Tensor}
  {x : E} {z : Y} {a : Arc} {r s t T α : ℝ}

open Cylinder
variable {D : E →L[ℝ] E} {V H : J → Field} {B : E ≃L[ℝ] E}

open Reading Panel AxialFamily
open Lens (zoom inspectAll)
open Outside (duration duration_pos)
open Metric
variable {L : Main.Setup} {i : Stage L} {c u v w : ℝ}

namespace Core
variable (A : Core i)

open Weighted

theorem precompact (a : RegularField i.T L.p.α U) (e : 0 ≤ c+1) :
    Precompact L.p.α (fun q : Core i => (q.reader c).use U) := by
  intro l Q b _ z m j
  obtain ⟨t,r,u,w,p,h⟩ := select l Q e
  obtain ⟨b',h₁⟩ := (Ultrafilter.eventually_exists_iff (f:=l)
    (P:=fun b' n => (Q n).b = b')).mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨d',h₂⟩ := (Ultrafilter.eventually_exists_iff (f:=l)
    (P:=fun d' n => (Q n).d = d')).mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  have s := converge (b:=b') (d:=d') (z:=(zoom t (shrink L*r) (center r p u)).act z)
    h.positive h.mass (valid L h.positive h.patchBound h.bound
      ((mem_closedBall_zero_iff.mp m.2).trans (by norm_num)) _)
    a L.p.holder i.cut.pos (h.inside (Weighted.sub _ m)) j
  have v := Lens.zoom_envelope (z:=z) L.p.holder one_pos h.gain h.time h.width h.space
    (S:=i.T) (Lens.full (Eventually.of_forall fun n =>
      ⟨(Q n).bounded.1,by simpa only [mul_one] using (Q n).fits⟩)) s
  obtain ⟨D,q,M,k,y⟩ := v
  refine ⟨D,q,M,k,?_⟩
  filter_upwards [y,h₁,h₂] with n a₀ j₁ j₂
  rw [←j₁,←j₂] at a₀
  exact a₀

def scope (i : Stage L) (e : 0 ≤ c+1) : Stage.Scope i (Core i) where
  read q := q.reader c
  length := Core.radius
  positive q := q.admits.pos
  smooth _ h q := q.smooth h c
  finite _ h := Reading.finite L.p.holder (precompact h e)

end Core

end Ricci5.CapLens
