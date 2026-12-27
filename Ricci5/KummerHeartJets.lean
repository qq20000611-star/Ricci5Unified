import Ricci5.KummerHeartView

/-! # Pointwise estimates on the two affine charts without chart restrictions -/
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

namespace Stamp
variable (m : Stamp w σ f v z)
include m

theorem estimate (i₀ : Tip) (d₀ : Bool) :
    Rescaling.Estimate w.toArchive 1 σ (scale f) (base f) (gain c f) (scale f)
      (fun _ => lateral) i₀ d₀ z :=
  m.anchor.resize (profile _ _) m.ratio one_pos _ _

theorem jets (i₀ : Tip) (d₀ : Bool) (j : J) :
    JetBound p 1 L.p.α (field w σ f i₀ d₀ j) z := by
  apply JetBound.congr (m.estimate i₀ d₀ false j)
  filter_upwards with y
  rw [field,read (t:=scale f y.1) (f y.1).positive,Rescaling.field]
  simp [Optics.factor,Optics.quantity]

omit m [FlatShape] in
theorem tends {F : ℕ → Field} (h : Decays p 1 α F z) (a : z ∈ slab 1) :
    Tendsto (fun i => F i z) p (𝓝 0) := by
  obtain ⟨D,u,j⟩ := h.fade
  rw [Metric.tendsto_nhds]
  intro ε k
  filter_upwards [j _ (half_pos k)] with i b
  rw [dist_zero_right,Real.norm_eq_abs]
  exact (b z (mem_of_mem_nhdsWithin a u)).trans_lt (half_lt_self k)

theorem source (i₀ : Tip) (d₀ : Bool) (j : J) :
    Tendsto (fun i => scale f i^2 * gain c f i * Reframe.record (scale f i) i₀ d₀ (w.F i)
      (atTime (σ i) (scale f i) z) (angle (base f i) (scale f i) z) (lateral z.2) j) p (𝓝 0) :=
  tends (F:=Rescaling.field w.toArchive σ (scale f) (base f) (gain c f) (scale f)
    (fun _ => lateral) i₀ d₀ true j) (m.estimate i₀ d₀ true j) m.timed.member

theorem feedback (i₀ : Tip) (d₀ : Bool) (j : J) :
    Tendsto (fun i => scale f i^2 * gain c f i * Reframe.record (scale f i) i₀ d₀
      (Optics.feedback w.toArchive i) (atTime (σ i) (scale f i) z) (angle (base f i) (scale f i) z)
        (lateral z.2) j) p (𝓝 0) :=
  tends (Echo.affine m.anchor (profile _ _) m.ratio one_pos i₀ d₀ j) m.timed.member

end Stamp

end Ricci5.Heart
