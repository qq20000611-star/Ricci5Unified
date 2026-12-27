import Ricci5.KummerConveyDistant

/-! # Uniform scale bounds where an exterior chart encounters the other core -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Convey

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens Rescaling
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.Terminal Terminal.Mirror Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {B : ℕ → Stage L} {a : Stage L} {i : ℕ}
    {σ δ θ g : ℕ → ℝ} {X : ℕ → E} {z : Y} {t r : ℝ} {j : J} {U : Tensor}

namespace Pair
variable (k : Pair w B)
include k

variable (P₀ : ∀ i, Probe (B i))

theorem crossing (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) (u : ¬ Far w P₀ z) :
    ∃ r, Anchor w.toArchive 1 (fun i => (P₀ i).shift) (fun i => (P₀ i).radius)
      (fun i => (P₀ i).x 0) (fun i => (P₀ i).gain c) z r := by
  let σ := fun i => (P₀ i).shift
  let δ := fun i => (P₀ i).radius
  let θ := fun i => (P₀ i).x 0
  let R := mass w.toArchive σ δ θ z
  let X := fun i => shiftAt (P₀ i).x (δ i) z
  have b : ∀ᶠ i in p, ρ (X i) < R i :=
    (Ultrafilter.eventually_not.mpr u).mono fun _ v => lt_of_not_ge v
  apply extract (W₀:=w.toArchive) (θ:=θ) one_pos (k.timed P₀ h)
  · refine ⟨32*(shrink L)⁻¹,by have := shrink_pos L; positivity,?_⟩
    filter_upwards [b,small_all w.toArchive] with i j o
    let f := k.move (P₀ i).focus
    let g := Microscope.sample f (σ i) (δ i) z (k.time ((P₀ i).valid.maps h))
    have a : 4*R i ≤ g.extent := o g
    have v : δ i ≤ ρ (X i) := (P₀ i).place d
    have t : Close g.pin f.pin (2*δ i) := (displace (P₀ i) h d).symm
    have l : R i/8 ≤ f.mass := (g.nearby f t (by linarith)).1
    have n : f.mass ≤ 4*(P₀ i).focus.mass := (k.transfer _).2
    have s : (P₀ i).focus.mass ≤ (shrink L)⁻¹*δ i := (P₀ i).valid.far.trans (P₀ i).scale
    change R i ≤ 32 * (shrink L)⁻¹ * δ i
    linarith only [l,s,n]
  · refine ⟨1,?_⟩
    filter_upwards [b] with i j
    rw [one_mul]
    exact ((P₀ i).place d).trans j.le
  refine ⟨2*(3:ℝ)^(c+1),?_⟩
  filter_upwards [b] with i j
  let q := P₀ i
  have a : q.focus.size ≥ 0 := q.focus.pos.le
  have v := enlarge_size _ _ (displace q h d)
  change clock L σ δ θ z i ≤ base L q.t q.x + 2*(2*q.radius) at v
  change |q.gain c * clock L σ δ θ z i ^ (c+1) / R i| ≤ _
  rw [mul_div_assoc,Probe.gain,Reading.weight,inv_div]
  have s : ρ q.x/2 < ρ (X i) := (q.valid.separate d).1
  refine Optics.cost e q.valid.regular.le (reach_pos _ _ q.valid.regular)
    (show 0 ≤ clock L σ δ θ z i from Real.sqrt_nonneg _) (positive w.toArchive _ _ _ _ _) ?_ ?_ (by norm_num)
  · linarith
  unfold Reading.reach
  linarith [base_nonneg L q.t q.x,q.large,q.positive]

end Pair

end Ricci5.Convey
