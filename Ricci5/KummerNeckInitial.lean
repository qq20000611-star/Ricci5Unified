import Ricci5.KummerNeckPoint

/-! # Initial values in the limiting stretch -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Neck

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Microscope (actual sample Turning Wide)
open BaseMetric (lateral height)
variable {V : Spin} {η : ℝ} {A : ℕ → Stage L} {F₀ : ∀ i, Focus (A i)}
    {τ : ℕ → ℝ}

variable {f : ∀ i, Focus (w.index i)}
namespace Stretch
variable (k : Stretch w σ δ f b T t)
include k

theorem initial (h : b = true) (d : 0 < ‖off x‖) (j : J) :
    Controlled p 1 L.p.α (data w σ δ f j) (0,x) := by
  have r : 0 < Outer.radius 0 (0,x) := by simpa [Outer.radius] using d
  have m := k.age.edge h x
  have a := Optics.exterior w.toArchive m one_pos (k.access r m.center) false j
  have l : JetBound p 1 L.p.α (data w σ δ f j) (0,x) := by
    apply JetBound.congr a
    filter_upwards with y
    change 1 * coeff c δ f y.1 * _ = coeff c δ f y.1 * _
    rw [one_mul]; rfl
  exact l.lower.value.drop L.p.holder.pos L.p.holder.lt.le

theorem start (h : b = true) (d : 0 < ‖off x‖) (j : J) :
    limit p (data w σ δ f j) (0,x) = 0 := by
  have m := (k.initial h d j).point (k.age.edge h x).member
  refine tendsto_nhds_unique m (tendsto_const_nhds.congr' ?_)
  filter_upwards with i
  change 0 = coeff c δ f i * w.exterior j i
    (atTime (σ i) (δ i) (0,x),shiftAt (center f i) (δ i) (0,x))
  rw [k.age.begins h,atTime,Pi.zero_apply,mul_zero,add_zero,w.zero,mul_zero]

theorem boundary (h : b = true) (d : 0 < ‖off x‖) (j : J) :
    ContinuousWithinAt (limit p (data w σ δ f j)) (Pipe.area b T) (0,x) := by
  apply ((k.initial h d j).local_limit.cont L.p.holder).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (continuousAt_fst (gt_mem_nhds (by simp : ((0,x) : Y).1 < (1:ℝ))))] with y e t
  exact ⟨e.2.1 h,le_of_lt t⟩

end Stretch

end Ricci5.Neck
