import Ricci5.KummerHeartJoin

/-! # Continuity of the extended time derivative -/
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

omit [FlatShape]

theorem past_after (b : 0 < z.1) : past F =ᶠ[𝓝 z] F := by
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds b)] with y h using ite_eq_left (le_of_lt h)

theorem past_before (b : z.1 < 0) : past F =ᶠ[𝓝 z] 0 := by
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds b)] with y h using ite_eq_right (not_le.mpr h)

theorem tempo_congr {G : Field} (q : F =ᶠ[𝓝 z] G) :
    Puncture.tempo F z = Puncture.tempo G z := by
  have h : Tendsto (fun t : ℝ => (t,z.2)) (𝓝 z.1) (𝓝 z) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (q.comp_tendsto h).deriv_eq

theorem past_rate (q : ∀ x, Smooth 1 F (0,x)) (a : ∀ x, F (0,x) = 0)
    (d : ∀ x, rate 1 F (0,x) = 0)
    (l : ContinuousWithinAt (rate 1 F) (slab 1) (0,x)) :
    ContinuousAt (Puncture.tempo (past F)) (0,x) := by
  apply (past_cont l (d x)).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually
    (gt_mem_nhds (show ((0,x) : Y).1 < 1 from zero_lt_one))] with y e
  rcases lt_trichotomy y.1 0 with b|b|b
  · rw [tempo_congr (past_before b),past,ite_eq_right b.not_ge]
    simp [Puncture.tempo]
  · have m : y = (0,y.2) := Prod.ext b rfl
    rw [m,past,ite_eq_left le_rfl,d]
    exact (join (q y.2) (a _) (d _)).deriv
  rw [tempo_congr (past_after b),past,ite_eq_left b.le,Puncture.tempo_eq (z:=y) ⟨b,e⟩]

end Ricci5.Heart
