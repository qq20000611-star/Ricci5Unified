import Ricci5.KummerReadingRepresent

/-! # Compactness of exterior read parameters on a fixed time strip -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter ℕ} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

open Panel
open Stage (Scope Series)
variable {A : Scope a K} {X : ∀ a : Stage L, Scope a K}

namespace Probe
variable {q : ℕ → Probe a}

structure Limit (p : Ultrafilter ℕ) (q : ℕ → Probe a) (c t r d : ℝ) (x : E) : Prop where
  time : Tendsto (fun i => (q i).shift) p (𝓝 t)
  width : Tendsto (fun i => (q i).radius) p (𝓝 r)
  gain : Tendsto (fun i => (q i).gain c) p (𝓝 d)
  space : Tendsto (fun i => (q i).pick) p (𝓝 x)

theorem select (p : Ultrafilter ℕ) (q : ℕ → Probe a) (e : 0 ≤ c+1) :
    ∃ t r d x, Limit p q c t r d x := by
  obtain ⟨_,_,u⟩ := ultra_compact (p:=p) (u:=fun i => (q i).shift) isCompact_Icc
    (Eventually.of_forall fun i => (q i).bounded)
  obtain ⟨_,_,v⟩ := ultra_compact (p:=p) (u:=fun i => (q i).radius) isCompact_Icc
    (Eventually.of_forall fun i => (q i).range)
  obtain ⟨_,_,w⟩ := ultra_compact (p:=p) (u:=fun i => (q i).gain c) isCompact_Icc
    (Eventually.of_forall fun i => (q i).compact_gain e)
  obtain ⟨_,_,y⟩ := ultra_compact (p:=p) (u:=fun i => (q i).pick) (isCompact_closedBall _ _)
    (Eventually.of_forall fun i => (q i).compact_pick)
  exact ⟨_,_,_,_,u,v,w,y⟩

variable {d : ℝ} (h : Limit p q c t r d x)
include h

theorem Limit.positive (m : ‖z.2‖ ≤ 2) : 0 < ρ ((Lens.zoom t r x).act z).2 := by
  have u := (physical.radius.cont.tendsto _).comp (h.space.add (h.width.smul_const z.2))
  apply lt_of_lt_of_le (half_pos (floor_pos a))
  apply ge_of_tendsto u
  filter_upwards with i
  have j := (q i).valid.separate m
  have e := Outside.same_radius (Outside.close_add (q i).close ((q i).radius • z.2)).1
  exact ((div_le_div_of_nonneg_right (q i).valid.lower (by norm_num : (0:ℝ)≤2)).trans
    j.1.le).trans_eq e

theorem Limit.inside (m : z ∈ slab 1) : (Lens.zoom t r x).act z ∈ slab a.T := by
  apply isClosed_Icc.mem_of_tendsto (h.time.add ((h.width.pow 2).mul_const z.1))
  exact Eventually.of_forall fun i => (q i).valid.maps m

end Probe

end Ricci5.Reading
