import Ricci5.KummerSpanGaugeFar

/-! # The value and two parabolic derivatives at the reference time -/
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

open Metric

def price (c : ℝ) (f : Focus a) (r : ℝ) := r / f.size^(c+1)

def sampleField (c : ℝ) (U : Tensor) (f : Focus a) (r : ℝ) (q : C2)
    (i₀ : Tip) (d₀ : Bool) (j : J) (z : Y) :=
  price c f r * Reframe.record r i₀ d₀ U
    (atTime (Reading.start a.T r f.t) r z) (angle f.u r z) q j

def total (F : Field) (z : Y) :=
  |F z| + |rate 1 F z| + |ds 0 (ds 0 F) z|

def amount (c : ℝ) (U : Tensor) (f : Focus a) (r : ℝ) (q : C2)
    (i₀ : Tip) (d₀ : Bool) (j : J) :=
  total (sampleField c U f r q i₀ d₀ j) (Reading.center a.T r f.t,0)

namespace Family
variable (k : Family w f R Q)
include k

theorem estimates (a : t ∈ Icc (0:ℝ) 1) (i₀ : Tip) (d₀ : Bool) :
    Estimate w.toArchive 1 (start f R) R (Heart.base f) (gain c f R) R (fun i _ => Q i) i₀ d₀ (t,0) := by
  obtain ⟨q,_,l⟩ := ultra_compact (p:=p) (u:=Q) (isCompact_closedBall 0 3)
    (k.valid.mono fun i d => by simpa [Metric.mem_closedBall] using d.size)
  by_cases h : ∀ᶠ i in p, R i ≤ 16*(f i).mass
  · exact k.central a h (by norm_num) l _ _
  exact k.far a ((Ultrafilter.eventually_not.mpr h).mono fun _ d => le_of_not_ge d) l _ _

theorem jets (a : t ∈ Icc (0:ℝ) 1) (i₀ : Tip) (d₀ : Bool) (j : J) :
    JetBound p 1 L.p.α (fun i => sampleField c (w.U i) (f i) (R i) (Q i) i₀ d₀ j) (t,0) := by
  apply JetBound.congr (k.estimates a i₀ d₀ false j)
  filter_upwards with y
  rw [Rescaling.field,Optics.factor,ite_eq_right (by decide : false ≠ true),one_mul]
  rfl

end Family

end Ricci5.SpanGauge
