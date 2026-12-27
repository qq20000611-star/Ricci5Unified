import Ricci5.KummerAtlasHeatCut

/-! # A finite normalized spacetime cover, with a two-sided partition of unity -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {X : Type*} [TopologicalSpace X] {J : Type*}

variable {S : Atlas X J T α} {p : ℝ × X}

structure Cover (S : Atlas X J T α) (B : ℝ) where
  tiles : Finset (Patch S B)
  covers : ∀ p ∈ zone T X, ∃ v : tiles, p ∈ v.val.core

theorem cover [CompactSpace X] (S : Atlas X J T α) (k : Fraction α) (b : 0 < B) :
    Nonempty (Cover S B) := by
  have r : zone T X ⊆ ⋃ v : Patch S B, v.core :=
    fun w h => mem_iUnion.mpr (Patch.center k b S w h)
  obtain ⟨L,e⟩ := (compact_zone (X:=X) T).elim_finite_subcover Patch.core Patch.core_open r
  refine ⟨⟨L,fun p h => ?_⟩⟩
  obtain ⟨v,m,u⟩ := mem_iUnion₂.mp (e h)
  exact ⟨⟨v,m⟩,u⟩

namespace Cover
variable (c : Cover S B)

def mass (p : ℝ × X) := ∑ v : c.tiles, (v.val.weight p)^2
def part (v : c.tiles) (p : ℝ × X) := v.val.weight p / c.mass p

theorem pos (h : p ∈ zone T X) : 0 < c.mass p := by
  obtain ⟨v,i⟩ := c.covers p h
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  exact ⟨v,Finset.mem_univ _,by rw [v.val.weight_one i]; norm_num⟩

theorem partition (h : p ∈ zone T X) :
    ∑ v : c.tiles, v.val.weight p * c.part v p = 1 := by
  simp only [part,←mul_div_assoc,←sq,←Finset.sum_div]
  exact div_self (c.pos h).ne'

theorem smooth_weight [T2Space X] (v : Patch S B) {a : Frame X J} (u : a ∈ S.frames)
    (d : z ∈ a.map.target) :
    ContDiffAt ℝ ∞ (fun y => v.weight (a.map.symm y)) z := by
  by_cases w : a.map.symm z ∈ v.carrier
  · have b := (v.carrier_mem w).1
    have f := (S.smooth a u v.a v.frame z.2 (a.target.mp d) (v.a.source.mp b)).1
    have j : ContDiffAt ℝ ∞ (change (a.between v.a)) z :=
      contDiffAt_fst.prodMk (f.comp _ contDiffAt_snd)
    apply (v.smooth.contDiffAt.comp z j).congr_of_eventuallyEq
    filter_upwards [(a.map.continuousAt_symm d) (v.a.map.open_source.mem_nhds b)] with y l
    exact v.weight_eq l
  apply (contDiffAt_const (c:=0)).congr_of_eventuallyEq
  filter_upwards [(a.map.continuousAt_symm d) (v.compact_carrier.isClosed.isOpen_compl.mem_nhds w)]
    with y l
  exact v.weight_off l

theorem smooth_mass [T2Space X] {a : Frame X J} (u : a ∈ S.frames) (d : z ∈ a.map.target) :
    ContDiffAt ℝ ∞ (fun y => c.mass (a.map.symm y)) z :=
  ContDiffAt.sum fun i _ => (smooth_weight i.val u d).pow 2

theorem smooth_part [T2Space X] (v : c.tiles) {a : Frame X J} (u : a ∈ S.frames)
    (d : z ∈ a.map.target) (l : z ∈ slab T) :
    ContDiffAt ℝ ∞ (fun y => c.part v (a.map.symm y)) z :=
  (smooth_weight v.val u d).div (c.smooth_mass u d) (c.pos (a.time'.mpr l)).ne'

end Cover

end Ricci5.AtlasHeat
