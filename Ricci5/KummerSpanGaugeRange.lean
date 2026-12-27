import Ricci5.KummerHeartAncient

/-! # All affine measurements from the center out to the support of the tests -/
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

structure Range (f : Focus a) (r : ℝ) (q : C2) : Prop where
  lo : f.mass ≤ 2*r
  hi : r ≤ 8 * Real.sqrt f.mass
  size : ‖q‖ ≤ 3
  normalized : 4*f.mass < r → radiusSq q = 1

def start (f : ∀ i, Focus (A i)) (R : ℕ → ℝ) (i : ℕ) :=
  Reading.start (A i).T (R i) (f i).t
def gain (c : ℝ) (f : ∀ i, Focus (A i)) (R : ℕ → ℝ) (i : ℕ) :=
  R i / (f i).size^(c+1)
def mark (f : ∀ i, Focus (A i)) (R : ℕ → ℝ) (i : ℕ) : Y :=
  (Reading.center (A i).T (R i) (f i).t,0)

structure Family (w : Batch (L:=L) e p n) (f : ∀ i, Focus (w.index i))
    (R : ℕ → ℝ) (Q : ℕ → C2) : Prop where
  valid : ∀ᶠ i in p, Range (f i) (R i) (Q i)

namespace Family
variable (k : Family w f R Q)
include k

theorem pos : ∀ᶠ i in p, 0 < R i :=
  k.valid.mono fun i d => by linarith [d.lo,(f i).positive]

theorem small : Tendsto R p (𝓝 0) := by
  have h := (Heart.small w f).sqrt.const_mul 8
  rw [Real.sqrt_zero,mul_zero] at h
  exact squeeze_zero' (k.pos.mono fun _ d => d.le) (k.valid.mono fun _ d => d.hi) h

theorem short : ∀ᶠ i in p, 4*R i ≤ (f i).extent := by
  filter_upwards [k.valid,(Grid.transition f w.small).eventually (ge_mem_nhds
    (show (0:ℝ)<1/32 by norm_num))] with i a d
  rw [div_le_iff₀ (f i).long] at d
  linarith [a.hi]

theorem fits : ∀ᶠ i in p, Admits (w.index i).T (R i) (f i).t := by
  have d := (k.small.pow 2).const_mul 2
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at d
  filter_upwards [k.pos,d.eventually_lt (tendsto_nhdsWithin_iff.mp w.time).1
    (Outside.duration_pos L)] with i a l
  exact ⟨a,l.le,(f i).time⟩

end Family

end Ricci5.SpanGauge
