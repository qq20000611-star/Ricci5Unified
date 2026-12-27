import Ricci5.KummerJunctionRigidity

/-! # Uniform solvability for the constrained physical parabolic family -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Junction

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open Lens (zoom inspect inspectAll)
open Voyage (Path rad size Vanish)
open Heart (scale gain)
open Kummer.EHBolt Kummer.Forms
variable {z : Y} {x : E} {t r s T M u v : ℝ} {j : J}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L} {σ g : ℕ → ℝ} {X : ℕ → E}
    {q : C2} {b : Bool} {i₀ : Tip} {d₀ : Bool} {f : ∀ i, Focus (w.index i)} {Q : ℕ → C2}

open Weighted

def Estimate (L : Setup) (n : ℕ) (e : 0 ≤ c+1) (δ C : ℝ) :=
  ∀ a : Stage L, a.size ≤ δ → ∀ F M, ProductAtlas.Symmetric F → 0 ≤ M →
    (CapLens.scope e a).data F M →
      ∃ v : Outside.Modes n, ∃ U, a.Reply F v U ∧ ‖v‖ ≤ C*M ∧ (CapLens.scope e a).bound U (C*M)

theorem inverse (e : 0 ≤ c+1) (d : Scene L c n) :
    ∃ δ C, 0 < δ ∧ 0 < C ∧ Estimate L n e δ C := by
  obtain ⟨δ,C,h,y,l⟩ := Problem.inverse _ L.p.holder (rigidity e d)
  refine ⟨δ,C,h,y,?_⟩
  intro a m F M b j k
  have u : |a.size| ≤ δ := (abs_of_pos (add_pos a.small a.positive)).le.trans m
  exact Stage.Scope.solution k (l a u F M (a.valid.source_iff.mpr k.1.regular)
    (ProductAtlas.symmetric_iff.mp b) j k)

theorem admissible (e : 0 ≤ c+1) (h : (n:ℝ) < c) (k : c < n+1) :
    ∃ δ C, 0 < δ ∧ 0 < C ∧ Estimate L n e δ C :=
  inverse e (Panel.Stage.Series.scene L h k)

end Ricci5.Junction
