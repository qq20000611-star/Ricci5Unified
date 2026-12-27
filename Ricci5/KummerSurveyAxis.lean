import Ricci5.KummerSurveyLimits

/-! # Radial coordinates at the selected torus fibre -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Survey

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
open Outside (Above)
open BaseMetric (lateral height)

omit [FlatShape] in
theorem lateral_eq (z : Y) : flatNorm (lateral z.2) = Outer.radius 0 z ^ 2 := by
  rw [Outer.radius,sub_zero]
  exact ((Outside.norm (lateral z.2) (height z.2)).symm.trans (by rw [BaseMetric.split]))

theorem above (s r : ℝ) : Above (axisPt s) 0 (r • (0:C2)) := by
  rw [Above,Outside.foot_axis,map_zero,smul_zero,map_zero,zero_add]

omit [FlatShape] in
theorem off_eq (s : ℝ) (k : 0 < r) (z : Y) :
    ‖off (axisPt s + r • z.2)‖ = r * Outer.radius 0 z := by
  rw [map_add,axisPt,map_smul,Outer.off_axis,smul_zero,zero_add,map_smul,norm_smul,
    Real.norm_eq_abs,abs_of_pos k,Outer.radius,sub_zero]

theorem local_radius (s : ℝ) (k : 0 < r) (h : r * Outer.radius 0 z ≤ physical.ι) :
    ρ (axisPt s + r • z.2) = r * Outer.radius 0 z := by
  rw [←off_eq s k,Outer.off_norm] at h ⊢
  exact physical.chart _ h

theorem nearby (f : Tendsto δ p (𝓝 0)) (k : ∀ᶠ i in p, 0 < δ i)
    (h : 0 < Outer.radius 0 z) (θ : ℕ → ℝ) (T : ℝ) :
    ∀ᶠ y in joint p T z, 0 < ρ (axisPt (θ y.1) + δ y.1 • y.2.2) := by
  have b := (Outer.radius_cont 0).continuousAt (x:=z) |>.tendsto.comp
    (joint_snd (l:=(p : Filter ℕ)) (T:=T) |>.mono_right nhdsWithin_le_nhds)
  have q := (f.comp (joint_fst (T:=T) (z:=z))).mul b
  rw [zero_mul] at q
  filter_upwards [q.eventually (ge_mem_nhds physical.injective),joint_fst.eventually k,
    b.eventually (lt_mem_nhds h)] with y m d j
  rw [local_radius _ d m]
  exact mul_pos d j

end Ricci5.Survey
