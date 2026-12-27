import Ricci5.KummerHeartHomogeneous

/-! # A single limiting time interval for all affine observations -/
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

def timeSet (b : Bool) (T : ℝ) := {u : ℝ | u < T ∧ (b = true → 0 < u)}

structure Run (w : Batch (L:=L) e p n) (σ : ℕ → ℝ) (f : ∀ i, Focus (w.index i))
    (v : Spin) (b : Bool) (T t : ℝ) : Prop where
  age : Ages.Interval p (time w.toArchive) (fun i => (f i).t) σ (scale f) b T t
  direction : v ∈ Mark.directions
  central : Tendsto (fun i => (f i).face) p (𝓝 v)

def move (σ δ : ℕ → ℝ) (z : Y) (i : ℕ) := Survey.origin (σ i) (δ i) z

theorem translate (σ : ℕ → ℝ) (f : ∀ i, Focus (w.index i)) (i₀ : Tip) (d₀ : Bool)
    (j : J) (z : Y) :
    Puncture.localize (field w σ f i₀ d₀ j) z =
      field w (move σ (scale f) z) f i₀ d₀ j := by
  funext i
  exact Survey.translate _ _ _ _ _ _

def solution (w : Batch (L:=L) e p n) (σ : ℕ → ℝ) (f : ∀ i, Focus (w.index i))
    (i₀ : Tip) (d₀ : Bool) (j : J) := limit p (field w σ f i₀ d₀ j)

theorem exists_run (w : Batch (L:=L) e p n) (f : ∀ i, Focus (w.index i))
    (a : 0 < r) (d : ∀ᶠ i in p, r * (f i).mass^2 ≤ (f i).t ∧
      (f i).t + r * (f i).mass^2 ≤ (w.index i).T) :
    ∃ σ v b T t, Run w σ f v b T t := by
  obtain ⟨σ,b,T,t,k⟩ := Ages.choose (D:=time w.toArchive) (τ:=fun i => (f i).t)
    (δ:=scale f) (Eventually.of_forall fun i => (f i).positive) a d
  obtain ⟨v,h,g⟩ := Grid.select p f
  exact ⟨σ,v,b,T,t,k,h,g⟩

end Ricci5.Heart
