import Ricci5.KummerAtlasHeatClass

/-! # Algebra of locally defined fields of class C-parabolic two plus alpha -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

theorem First.total {I : Type*} [Fintype I] {f : I → Field} (q : ∀ i, First T α (f i) z) :
    First T α (fun y => ∑ i, f i y) z := by
  classical
  have r (L : Finset I) : First T α (fun y => ∑ i ∈ L, f i y) z := by
    induction L using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact First.const 0
    | insert i L e h =>
      simp only [Finset.sum_insert e]; exact (q i).add h
  exact r _

namespace Second

theorem const (c : ℝ) : Second T α (fun _ => c) z := by
  refine ⟨Eventually.of_forall fun _ => Smooth.const c,First.const c,fun i => ?_,?_⟩
  · apply (First.const 0).congr
    filter_upwards with y
    simp [ds,show slice (fun _ => c) y.1 = (fun _ => c) from rfl]
  apply (Local.const 0).congr
  filter_upwards with y
  simp [rate]

variable (a : Second T α F z) (b : Second T α G z)
include a

theorem congr (h : F =ᶠ[𝓝 z] G) : Second T α G z := by
  refine ⟨?_,a.value.congr (h.filter_mono nhdsWithin_le_nhds),
    fun i => (a.space i).congr ((same_ds h i).filter_mono nhdsWithin_le_nhds),
    a.time.congr ((same_rate h).filter_mono nhdsWithin_le_nhds)⟩
  filter_upwards [a.smooth,mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr h)]
    with y j e using j.congr (show G =ᶠ[𝓝 y] F from EventuallyEq.symm e)

include b

theorem add (p : 0 < T) : Second T α (fun y => F y+G y) z := by
  refine ⟨?_,a.value.add b.value,fun i => ?_,?_⟩
  · filter_upwards [a.smooth,b.smooth] with y f g using f.add g
  · apply ((a.space i).add (b.space i)).congr
    filter_upwards [a.smooth,b.smooth] with y f g using (f.ds_add g i).symm
  apply (a.time.add b.time).congr
  filter_upwards [a.smooth,b.smooth,self_mem_nhdsWithin] with y f g n using (f.rate_add g p n).symm

theorem mul (p : 0 < T) : Second T α (fun y => F y*G y) z := by
  refine ⟨?_,a.value.mul b.value,fun i => ?_,?_⟩
  · filter_upwards [a.smooth,b.smooth] with y f g using f.mul g
  · apply (((a.space i).mul b.value).add (a.value.mul (b.space i))).congr
    filter_upwards [a.smooth,b.smooth] with y f g using (f.ds_mul g i).symm
  apply ((a.time.mul b.value.zero).add (a.value.zero.mul b.time)).congr
  filter_upwards [a.smooth,b.smooth,self_mem_nhdsWithin] with y f g n using (f.rate_mul g p n).symm

end Second

theorem Second.total {I : Type*} [Fintype I] {f : I → Field} (p : 0 < T)
    (q : ∀ i, Second T α (f i) z) : Second T α (fun y => ∑ i, f i y) z := by
  classical
  have r (L : Finset I) : Second T α (fun y => ∑ i ∈ L, f i y) z := by
    induction L using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Second.const 0
    | insert i L e h =>
      simp only [Finset.sum_insert e]; exact (q i).add h p
  exact r _

end Ricci5.AtlasHeat
