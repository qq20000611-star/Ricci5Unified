import Ricci5.KummerHeartCosts

/-! # The affine reading at any point of a model chart -/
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

def view (r s t u : ℝ) (i₀ : Tip) (d₀ : Bool) (U : Tensor) :=
  inspectAll r s t (CapLens.center t 0 u) (carry t i₀ d₀ U)

def field (w : Batch (L:=L) e p n) (σ : ℕ → ℝ) (f : ∀ i, Focus (w.index i))
    (i₀ : Tip) (d₀ : Bool) (j : J) (i : ℕ) :=
  view (gain c f i) (σ i) (scale f i) (base f i) i₀ d₀ (w.U i) j

omit [FlatShape] in
theorem position (h : 0 < r) (u : ℝ) (x : E) :
    CapLens.center r 0 u + r • x = flat (r • lateral x,u+r*height x) := by
  apply (CapLens.basis h).injective
  change CapLens.frame r _ = CapLens.frame r _
  rw [CapLens.frame_at h]
  simpa only [one_mul,one_smul,zero_add] using CapLens.location h 0 u 1 x

theorem read (h : 0 < t) (r s u : ℝ) (i₀ : Tip) (d₀ : Bool) (U : Tensor) (z : Y) (j : J) :
    view r s t u i₀ d₀ U j z =
      r * Reframe.record t i₀ d₀ U (atTime s t z) (angle u t z) (lateral z.2) j := by
  change r * live (carry t i₀ d₀ U) (atTime s t z,CapLens.center t 0 u + t • z.2) j = _
  rw [position h,Reframe.carry_at h]
  rfl

omit [FlatShape] in
theorem profile (x : E) (p : Filter ℕ) :
    Profile p x (fun _ => lateral) (lateral x) := by
  exact (Rescaling.Profile.fixed p x).comp (k:=lateral) (by unfold lateral; fun_prop)

end Ricci5.Heart
