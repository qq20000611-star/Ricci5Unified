import Ricci5.KummerCoveringTwist
import Ricci5.KummerFluxBound

/-! # Cost observed on any sufficiently late stage of the construction -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space Sharp)
open ALE (Spin)
open Canvas (Room sample decode)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
open Nonlinear (order Solution)
open Parcel (Run)
open Pencil (Stroke Sheet)
open AxialFamily (fits patch)
open BaseMetric (height lateral Good)
open Outside (Above project)
open Portal (Active)
open Flux (moment spot center)
variable [FlatShape] {L : Setup} {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
    {w : Run L order p} {A : ∀ i, RingAt (w.index i)}
    {Q : ∀ i, Probe (w.index i)} {R : ∀ i, Core (w.index i)}
    {A₀ A₁ : Site} {P : FiveManifold} {b : Tip} {d : Bool} {q : C2} {v : Spin}

def sizeAt (i : ChartIndex) (v : Spin) (q : C2) :=
  match i with
  | .window _ => (1:ℝ)
  | .cap _ _ => radial (v,q)

theorem size_positive (h : Mark.Band v) (i : ChartIndex) (q : C2) : 0 < sizeAt i v q := by
  cases i
  · exact one_pos
  exact cap_radius_pos h _

theorem size_le_weight (h : Mark.Band v) (i : ChartIndex) (q : C2) :
    sizeAt i v q ≤ weight i v q := by
  cases i
  · exact le_rfl
  change radial (v,q) ≤ Mark.scale v + Barrier.root (fibreSquare q)
  have k : 0 ≤ Barrier.root (fibreSquare q) := Real.sqrt_nonneg _
  have j := h.scale_pos
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (add_nonneg j.le k)
  rw [radial_eq,Barrier.radius_fourth j]
  have n := Barrier.root_fourth (fibreSquare_nonneg q)
  calc
    _ = Mark.scale v ^ 4 + Barrier.root (fibreSquare q)^4 := by rw [n]
    _ ≤ _ := by
      apply sub_nonneg.mp
      ring_nf
      positivity

def heightBound (l : ℝ) := 1 + l⁻¹

def phaseAt (a : Stage L) (t : ℝ) (A : Site) (P : FiveManifold) :=
  Rhythm.line L a.l a.H t (height (A.chart P))

def billAt (a : Stage L) (U : Tensor) (t : ℝ) (A : Site) (P : FiveManifold) :=
  price (Canvas.plate patch A.index) (localValue A.index) (phaseAt a t A P)
    (lateral (A.chart P)) (decode (live (A.take U) (t,A.chart P)))

def radiusAt (a : Stage L) (t : ℝ) (A : Site) (P : FiveManifold) :=
  sizeAt A.index (phaseAt a t A P).value (lateral (A.chart P))

def Affordable (a : Stage L) (U : Tensor) (t : ℝ) (P : FiveManifold) :=
  ∃ A : Site, Good patch A P ∧ radiusAt a t A P * billAt a U t A P ≤
      heightBound a.l * radiusAt a t A P - 1

def View (a : Stage L) (U : Tensor) (t : ℝ) (P : FiveManifold) (r y : ℝ) :=
  ∃ A : Site, Good patch A P ∧ radiusAt a t A P = r ∧ billAt a U t A P = y

theorem View.apply (e : View a U t P r M)
    (h : r * M ≤ heightBound a.l * r - 1) : Affordable a U t P := by
  obtain ⟨A,d,i,j⟩ := e
  exact ⟨A,d,by rw [i,j]; exact h⟩

theorem View.drop (e : View a U t P r M)
    (i : 0 ≤ r) (h : r * M ≤ -1) : Affordable a U t P :=
  e.apply (by
    have g := add_nonneg zero_le_one (inv_nonneg.mpr a.small.le)
    linarith [mul_nonneg (show 0 ≤ heightBound a.l from g) i])

def satisfied (q : RingAt a) (U : Tensor) := Affordable a U (moment q) (spot q)

end Ricci5.Covering
