import Ricci5.KummerVoyageOrbit

/-! # Observation sequences with a two-sided parabolic time margin -/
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
def size (L : Setup) (σ : ℕ → ℝ) (X : ℕ → E) (i : ℕ) := base L (σ i) (X i)
def rad (X : ℕ → E) (i : ℕ) := ρ (X i)

def Vanish (w : Batch (L:=L) e p n) (σ g : ℕ → ℝ) (X : ℕ → E) :=
  ∀ j, Tendsto (fun i => g i * w.exterior j i (σ i,X i)) p (𝓝 0)

structure Path (w : Batch (L:=L) e p n) (σ g : ℕ → ℝ) (X : ℕ → E) : Prop where
  pos : ∀ i, 0 < rad X i
  margin : ∃ ε > 0, ∀ i, ε * rad X i ^ 2 ≤ σ i ∧ σ i + ε * rad X i ^ 2 ≤ (w.index i).T
  cost : ∃ M, ∀ᶠ i in p, |g i * weight L c (σ i) (X i)| ≤ M

namespace Path
variable (k : Path w σ g X)
include k

theorem interior (i : ℕ) : σ i ∈ Ioo 0 (w.index i).T := by
  obtain ⟨ε,h,b⟩ := k.margin
  have v := mul_pos h (sq_pos_of_pos (k.pos i))
  exact ⟨v.trans_le (b i).1,(lt_add_of_pos_right _ v).trans_le (b i).2⟩

theorem marked (i : ℕ) : σ i ∈ Ico 0 (duration L) :=
  ⟨(k.interior i).1.le,(k.interior i).2.trans (w.index i).bound⟩

theorem slow (i : ℕ) : 0 < size L σ X i := base_pos (k.marked i) _

theorem positive (i : ℕ) : 0 < weight L c (σ i) (X i) := weight_pos _ _ _ (k.pos _)
end Path

end Ricci5.Voyage
