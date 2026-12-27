import Ricci5.KummerVoyageTouch

/-! # The canonical representative gives equal absolute component values -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Voyage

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
open Kummer.Terminal Terminal.Mirror
open Outside (Above foot)
open BaseMetric (lateral height)
variable {x' : E} {U₀ : Tensor} {i₀ : Tip} {u v l B : ℝ}
omit [FlatShape] in
theorem axis (r u v : ℝ) (q : C2) :
    (axisPt u + r • flat (q,v)) 0 = u + r*v := by
  have m : axisPt u 0 = u := by simp [axisPt,AxisHeat.e]
  rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,m]
  rfl

theorem projection (r u v : ℝ) (q : C2) :
    foot (axisPt u + r • flat (q,v)) = Kummer.periods (r • q) := by
  rw [Outside.foot_add,Outside.foot_axis,zero_add,←map_smul,Prod.smul_mk,Outside.foot_flat]

theorem observe (s : ProductAtlas.Symmetric U₀) (m : 0 < ρ x) (a : Above x i₀ (r • q))
    (e : Real.cos (u+r*v) = Real.cos (x 0)) (t : ℝ) (j : J) :
    |component U₀ j (t,axisPt u + r • flat (q,v))| = |component U₀ j (t,x)| := by
  have d : foot x = halfPeriod i₀ + foot (axisPt u + r • flat (q,v)) := by
    rw [projection]; exact a
  exact read s (by rw [←Outside.half _ d]; exact m) d (by rw [axis,e]) j t

omit [FlatShape] in
theorem normal (t r : ℝ) (q : C2) (h : 0 < flatNorm q) :
    0 < Outer.radius 0 (t,flat (q,r)) := by
  rw [Outer.radius,sub_zero]
  have e := Outside.norm q r
  by_contra! l
  have f := le_antisymm l (norm_nonneg _)
  rw [f] at e
  nlinarith

end Ricci5.Voyage
