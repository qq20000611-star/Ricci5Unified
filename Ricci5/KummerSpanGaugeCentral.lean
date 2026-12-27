import Ricci5.KummerSpanGaugeWindows

/-! # Radii comparable to the central mass -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.SpanGauge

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
open Rescaling (Anchor Profile mass clock Estimate centerAt)
open CapScale (dilate)
open Heart (scale)
variable {f : ∀ i, Focus (w.index i)} {i₀ : Tip} {d₀ : Bool} {v : Spin}
variable {Q : ℕ → C2}

namespace Family
variable (k : Family w f R Q)
include k

variable (a₀ : t ∈ Icc (0:ℝ) 1)
include a₀

theorem anchored (h : ∀ᶠ i in p, R i ≤ M * (f i).mass) (u : 0 < M) :
    ∃ r, Anchor w.toArchive 1 (start f R) R (Heart.base f) (gain c f R) (t,0) r := by
  refine Rescaling.extract one_pos (k.timed a₀) ⟨16,by norm_num,?_⟩
    ⟨8*M,?_⟩ ⟨8*M*2^(c+1),?_⟩
  · filter_upwards [k.valid,k.bounds a₀] with i g d
    linarith [g.lo,d.2.1]
  · filter_upwards [h,k.bounds a₀] with i g d
    linarith [mul_le_mul_of_nonneg_left d.1 u.le]
  filter_upwards [h,k.bounds a₀,k.pos] with i g d l
  rw [mul_div_assoc]
  exact Optics.cost e l.le (f i).pos (Real.sqrt_nonneg _) (Rescaling.positive _ _ _ _ _ i)
    (by linarith [mul_le_mul_of_nonneg_left d.1 u.le]) d.2.2.1 (by norm_num)

theorem central (h : ∀ᶠ i in p, R i ≤ M * (f i).mass) (u : 0 < M)
    (l : Tendsto Q p (𝓝 q)) (i₀ : Tip) (d₀ : Bool) :
    Estimate w.toArchive 1 (start f R) R (Heart.base f) (gain c f R) R (fun i _ => Q i) i₀ d₀ (t,0) := by
  obtain ⟨r,a⟩ := k.anchored a₀ h u
  exact a.resize (Rescaling.Profile.const _ l) a.scale a.positive _ _

end Family

end Ricci5.SpanGauge
