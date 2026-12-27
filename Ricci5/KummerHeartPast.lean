import Ricci5.KummerHeartInterior

/-! # Extension of spatial derivatives by zero -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Heart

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
open Rescaling (Anchor Profile mass clock)
open CapScale (dilate)
open Microscope (phase)
variable {f : ∀ i, Focus (w.index i)} {i₀ : Tip} {d₀ : Bool} {v : Spin}

def past (F : Field) (z : Y) : ℝ := if 0 ≤ z.1 then F z else 0

omit [FlatShape] in
theorem past_ds (F : Field) (i : Ix) : ds i (past F) = past (ds i F) := by
  funext y
  by_cases m : 0 ≤ y.1
  · have h : AtlasHeat.slice (past F) y.1 = AtlasHeat.slice F y.1 := by
      ext x; simp [AtlasHeat.slice,past,m]
    rw [ds,h,past,ite_eq_left m]; rfl
  have h : AtlasHeat.slice (past F) y.1 = fun _ => 0 := by
    ext x; simp [AtlasHeat.slice,past,m]
  rw [ds,h,past,ite_eq_right m]
  simp

omit [FlatShape] in
theorem ds_zero {F : Field} (h : ∀ x, F (0,x) = 0) (i : Ix) (x : E) :
    ds i F (0,x) = 0 := by
  have a : AtlasHeat.slice F 0 = fun _ => 0 := funext h
  simp [ds,a]

omit [FlatShape] in
theorem past_cont (a : ContinuousWithinAt F (slab 1) (0,x)) (g : F (0,x) = 0) :
    ContinuousAt (past F) (0,x) := by
  have h : past F (0,x) = 0 := by simp [past,g]
  have r : ContinuousWithinAt (past F) (slab 1) (0,x) :=
    a.congr (fun y k => ite_eq_left k.1) (ite_eq_left le_rfl)
  have l : ContinuousWithinAt (past F) {y | y.1 < 0} (0,x) :=
    (continuousWithinAt_const (b:=(0:ℝ))).congr (fun _ k => ite_eq_right (not_le.mpr k)) h
  apply (r.union l).continuousAt
  filter_upwards [continuousAt_fst.eventually
    (gt_mem_nhds (show ((0,x) : Y).1 < 1 from zero_lt_one))] with y m
  exact (le_or_gt 0 y.1).imp (fun k => ⟨k,m.le⟩) id

end Ricci5.Heart
