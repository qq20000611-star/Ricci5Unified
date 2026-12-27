import Ricci5.KummerCapLensReader

/-! # Subsequences inside a fixed truncated cap family -/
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

open Cylinder

structure Limit (l : Ultrafilter ℕ) (Q : ℕ → Core i) (c t r u w : ℝ) (p : C2) : Prop where
  time : Tendsto (fun n => (Q n).shift) l (𝓝 t)
  angle : Tendsto (fun n => (Q n).u) l (𝓝 u)
  mass : Tendsto (fun n => (Q n).mass) l (𝓝 r)
  gain : Tendsto (fun n => (Q n).gain c) l (𝓝 w)
  plane : Tendsto (fun n => (Q n).p) l (𝓝 p)
  positive : 0 < r
  patchBound : 256*r ≤ patch
  bound : ‖p‖ ≤ 4

theorem select (l : Ultrafilter ℕ) (Q : ℕ → Core i) (e : 0 ≤ c+1) :
    ∃ t r u w p, Limit l Q c t r u w p := by
  obtain ⟨_,_,a⟩ := ultra_compact (p:=l) (u:=fun n => (Q n).shift) isCompact_Icc
    (Eventually.of_forall fun n => (Q n).bounded)
  obtain ⟨_,_,f⟩ := ultra_compact (p:=l) (u:=fun n => (Q n).u) isCompact_Icc
    (Eventually.of_forall fun n => (Q n).angle)
  obtain ⟨r,b,g⟩ := ultra_compact (p:=l) (u:=fun n => (Q n).mass)
    (isCompact_Icc (a:=Reading.floor i) (b:=patch/256)) (Eventually.of_forall fun n =>
      ⟨(Q n).lower,by linarith [(Q n).small]⟩)
  obtain ⟨_,_,h⟩ := ultra_compact (p:=l) (u:=fun n => (Q n).gain c) isCompact_Icc
    (Eventually.of_forall fun n => (Q n).compact_gain e)
  obtain ⟨_,m,y⟩ := ultra_compact (p:=l) (u:=fun n => (Q n).p)
    (isCompact_closedBall (0:C2) 4) (Eventually.of_forall fun n =>
      mem_closedBall_zero_iff.mpr (Q n).bound)
  exact ⟨_,_,_,_,_,a,f,g,h,y,(floor_pos i).trans_le b.1,by linarith [b.2],
    mem_closedBall_zero_iff.mp m⟩

variable {l : Ultrafilter ℕ} {Q : ℕ → Core i} (h : Limit l Q c t r u w p)
include h

theorem Limit.space : Tendsto (fun n => (Q n).origin) l (𝓝 (center r p u)) :=
  flat.continuous.continuousAt.tendsto.comp ((h.mass.smul h.plane).prodMk_nhds h.angle)

theorem Limit.width : Tendsto (fun n => (Q n).radius) l (𝓝 (shrink L*r)) :=
  h.mass.const_mul _

theorem Limit.inside (m : z ∈ slab 1) :
    (zoom t (shrink L*r) (center r p u)).act z ∈ slab i.T := by
  apply isClosed_Icc.mem_of_tendsto (h.time.add ((h.width.pow 2).mul_const z.1))
  exact Eventually.of_forall fun n => (Q n).maps m

end Core

end Ricci5.CapLens
