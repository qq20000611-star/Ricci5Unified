import Ricci5.KummerCapReadPull

/-! # Descent to the circle and the full O(−2) overlap for localized tensor values -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapRead

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open Kummer.Residual (Form)
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {T α S t r s : ℝ} {z y : Y} {x : E} {p q i j : C2}
  {a a' : Arc} {b b' : Tip} {d d' : Bool} {c : J}

variable [FlatShape] {W V U : Tensor} {P : FiveManifold}

theorem at_site (m : p ∈ affineDomain) (h : r ∈ a.map.target)
    (S : ℝ) (b : Tip) (W : Tensor) (t : ℝ) (d : Bool) :
    field S b W t r d p = keep S p • block (live ((site b d a).take W) (t,flat (p,r))) := by
  rw [field,own m (arc_at r).choose_spec h b d W t rfl]
  unfold get live Site.take
  dsimp only
  rw [realPoint_eq]

theorem circle (u : Collar.Fits S) (b : Tip) (W : Tensor) (t : ℝ) (e : Circle.exp r = Circle.exp s) :
    field S b W t r = field S b W t s := by
  funext d p
  by_cases m : p ∈ affineDomain
  · rw [field,field,own m (arc_at r).choose_spec (arc_at s).choose_spec b d W t e]
  rw [outside u m,outside u m]

theorem overlap (u : Collar.Fits S) (b : Tip) (W : Tensor) (t r : ℝ) :
    BoltFrame.Match (field S b W t r) := by
  intro p e i j
  unfold field
  rw [switch _ e]
  by_cases m : p ∈ affineDomain
  · obtain ⟨l,g⟩ := other b m e r
    have v := entry b false m (arc_at r).choose_spec
    have w := entry b true l (arc_at r).choose_spec
    rw [←g] at w ⊢
    have q : (site b false (arc_at r).choose).plane (realPoint b false p r).1 = p :=
      (site b false (arc_at r).choose).plane.right_inv
        (by rwa [site_target] : p ∈ (site b false (arc_at r).choose).plane.target)
    simp only [_root_.smul_apply,compare v w W t i j,q]
    rfl
  rw [(off u m).self_of_nhds,zero_smul,zero_smul]
  rfl

theorem symm (S : ℝ) (b : Tip) (W : Tensor) (t r : ℝ) (d : Bool) (p : C2) :
    Mark.Symm (field S b W t r d p) := by
  intro i j
  simp only [field,get,_root_.smul_apply,symmetric _ i j]

end Ricci5.CapRead
