import Ricci5.KummerRescalingExtract

/-! # An exterior observation entering the core has a comparable physical radius -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Rescaling

open Kummer.AxisHeat ProductAtlas AtlasHeat Parametrix Cylinder Upgrade Optics
variable {I : Type*} {l : Filter I} {T α : ℝ} {x : E} {z : Y} {b : Bool}
variable {P V W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : I → E → V} {G : I → E → W} {v : V} {w : W} {d : I → V} {k : V → W}

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open Reading Panel CapLens
open BaseMetric (height lateral)
open Microscope (atTime angle)
open CapScale (dilate)
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {j : J} {p : Ultrafilter ℕ} {e : 0 ≤ c+1}
    {σ δ g₀ θ R : ℕ → ℝ} {a u r s t κ : ℝ} {q q' : C2} {H : ℕ → E → C2}
    {i₀ : Tip} {d₀ : Bool}

variable {W₀ : GroupData (L:=L) e p n}
variable (m : Anchor W₀ T σ δ θ g₀ z r)

variable {C : ∀ i, Core (W₀.index i)} {n₀ : ℕ} {y : Y}
    {Φ : ℕ → E → E} {A : Stage L} {U : Tensor}

open Outside (Above ρ component)
open Kummer.EHBolt Kummer.Forms

open Microscope (Focus)
open Kummer.Terminal Terminal.Mirror

variable (P₀ : ∀ i, Probe (W₀.index i))

theorem crossing (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) (u : ¬ far W₀ P₀ z) :
    ∃ r, Anchor W₀ 1 (fun i => (P₀ i).shift) (fun i => (P₀ i).radius)
      (fun i => (P₀ i).x 0) (fun i => (P₀ i).gain c) z r := by
  let σ := fun i => (P₀ i).shift
  let δ := fun i => (P₀ i).radius
  let θ := fun i => (P₀ i).x 0
  let R := mass W₀ σ δ θ z
  let X := fun i => shiftAt (P₀ i).x (δ i) z
  have b : ∀ᶠ i in p, ρ (X i) < R i :=
    (Ultrafilter.eventually_not.mpr u).mono fun _ v => lt_of_not_ge v
  apply extract (θ:=θ) one_pos (timed_probe W₀ P₀ h)
  · refine ⟨8*(shrink L)⁻¹,by have := shrink_pos L; positivity,?_⟩
    filter_upwards [b,small_all W₀] with i j k
    let f := (P₀ i).focus
    let g := Microscope.sample f (σ i) (δ i) z ((P₀ i).valid.maps h)
    have a : 4*R i ≤ g.extent := k g
    have v : δ i ≤ ρ (X i) := (P₀ i).place d
    have t : Close g.pin f.pin (2*δ i) := (displace (P₀ i) h d).symm
    have l : R i/8 ≤ f.mass := (g.nearby f t (by linarith)).1
    have s : f.mass ≤ (shrink L)⁻¹*δ i := (P₀ i).valid.far.trans (P₀ i).scale
    change R i ≤ 8 * (shrink L)⁻¹ * δ i
    linarith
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
    (show 0 ≤ clock L σ δ θ z i from Real.sqrt_nonneg _) (positive W₀ _ _ _ _ _) ?_ ?_ (by norm_num)
  · linarith
  unfold Reading.reach
  linarith [base_nonneg L q.t q.x,q.large,q.positive]

end Ricci5.Rescaling
