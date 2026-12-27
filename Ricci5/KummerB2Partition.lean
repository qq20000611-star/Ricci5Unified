import Ricci5.KummerB2Cover
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # A finite smooth partition subordinate to the smaller charts -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Y ι : Type*} [TopologicalSpace Y] {R : ℝ} {site : Y → ι}

namespace Cover
variable (C : Cover R site)



def bump : ContDiffBump (0:X) := ⟨R/4,R/2,by linarith [C.pos],by linarith [C.pos]⟩

open Classical in
def cutoff (i : ι) (y : Y) :=
  if y ∈ C.patch i then C.bump ((C.chart i).symm y) else 0

theorem cutoff_off (i y) (a : y ∉ C.core i) : C.cutoff i y = 0 := by
  unfold cutoff
  split
  · rename_i h
    apply C.bump.zero_of_le_dist
    apply le_of_not_gt
    intro e
    exact a ⟨_,mem_closedBall.mpr e.le,(C.in_image h).2⟩
  · rfl

theorem cutoff_smooth [T2Space Y] (i) : C.Smooth (C.cutoff i) := by
  intro j x hx
  by_cases d : C.chart j x ∈ C.patch i
  · have b : ContDiffAt ℝ ∞ (fun y => C.bump (C.Tr j i y)) x :=
      C.bump.contDiff.contDiffAt.comp x (C.transition _ _ _ hx d)
    apply b.congr_of_eventuallyEq
    filter_upwards [(C.chart j).continuousAt (C.source j hx)
      |>.eventually ((C.patch_open i).mem_nhds d)] with y hy
    change C.chart j y ∈ C.patch i at hy
    simp [cutoff,hy,Tr]
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  have h : C.chart j x ∈ (C.core i)ᶜ := fun e => d (C.core_le i e)
  exact ((C.chart j).continuousAt (C.source j hx)
    |>.eventually ((C.core_closed i).isOpen_compl.mem_nhds h)).mono fun _ k => C.cutoff_off _ _ k

theorem cutoff_pos (i x) (a : x ∈ ball (0:X) (R/2)) : 0 < C.cutoff i (C.chart i x) := by
  have d := ball_subset_ball (half_le_self C.pos.le) a
  rw [cutoff,ite_eq_left (show C.chart i x ∈ C.patch i from ⟨x,d,rfl⟩),
    (C.chart i).left_inv (C.source i d)]
  exact C.bump.pos_of_mem_ball a

structure Partition where
  index : Finset ι
  weight : ι → Y → ℝ
  smooth : ∀ i, C.Smooth (weight i)
  off : ∀ i y, y ∉ C.core i → weight i y = 0
  sum : ∀ y, ∑ i ∈ index, weight i y = 1

theorem partition [T2Space Y] [CompactSpace Y] : Nonempty C.Partition := by
  let U := fun i => C.chart i '' ball 0 (R/2)
  have o i : IsOpen (U i) := (C.chart i).isOpen_image_of_subset_source isOpen_ball
    ((ball_subset_ball (half_le_self C.pos.le)).trans (C.source _))
  have v : univ ⊆ ⋃ i, U i :=
    fun y _ => mem_iUnion.mpr ⟨site y,0,mem_ball_self (half_pos C.pos),C.center y⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U o v
  let d := fun y => ∑ i ∈ s, C.cutoff i y
  have pos y : 0 < d y := by
    obtain ⟨i,hi,t⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    apply Finset.sum_pos' _ ⟨i,hi,?_⟩
    · intro j _
      unfold cutoff
      split
      · exact C.bump.nonneg
      · exact le_rfl
    · obtain ⟨x,a,rfl⟩ := t
      exact C.cutoff_pos i x a
  refine ⟨s,(fun i y => C.cutoff i y / d y),?_,?_,?_⟩
  · intro i j x hx
    have a : ContDiffAt ℝ ∞ (fun y => d (C.chart j y)) x :=
      ContDiffAt.sum fun k _ => C.cutoff_smooth k j x hx
    exact (C.cutoff_smooth i j x hx).div a (pos _).ne'
  · intro i y hy
    rw [C.cutoff_off i y hy,zero_div]
  · intro y
    rw [← Finset.sum_div]
    exact div_self (pos y).ne'

end Cover
end Ricci5.Kummer.AxialGauge
