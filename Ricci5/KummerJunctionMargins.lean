import Ricci5.KummerJunctionCore

/-! # Control of the time margin and scale under a bounded cap displacement -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Junction

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open Lens (zoom inspect inspectAll)
open Voyage (Path rad size Vanish)
open Heart (scale gain)
open Kummer.EHBolt Kummer.Forms
variable {z : Y} {x : E} {t r s T M u v : ℝ} {j : J}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L} {σ g : ℕ → ℝ} {X : ℕ → E}
    {q : C2} {b : Bool} {i₀ : Tip} {d₀ : Bool} {f : ∀ i, Focus (w.index i)} {Q : ℕ → C2}

open BaseMetric (height lateral)
variable {A : ∀ i, Core (w.index i)} {D : Core a}

variable (A : ∀ i, Core (w.index i))

theorem sizes (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) :
    ∀ᶠ i in p, (A i).mass / 8 ≤ (visit (A i) h).mass ∧
      (visit (A i) h).mass ≤ 8 * (A i).mass ∧ (visit (A i) h).size ≤ 2 * (A i).clockSize := by
  filter_upwards [(Grid.inner (fun i => (A i).focus) w.small).eventually
    (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i m
  rw [div_le_iff₀ (A i).focus.long,one_mul] at m
  apply Rescaling.small_move (f:=(A i).focus) h d (A i).admits
  have l : shrink L ≤ 1/32 := min_le_left _ _
  change 4*(shrink L * (A i).focus.mass) ≤ _
  nlinarith [(A i).focus.positive]

theorem room (h : z.1 ∈ Ioo (0:ℝ) 1) (d : ‖z.2‖ ≤ 2) :
    Interior w (fun i => visit (A i) (Ioo_subset_Icc_self h)) := by
  let r := min z.1 (1-z.1)
  have b : 0 < r := lt_min h.1 (sub_pos.mpr h.2)
  have l := shrink_pos L
  refine ⟨r * (shrink L / 8)^2,by positivity,?_⟩
  filter_upwards [sizes A (Ioo_subset_Icc_self h) d] with i m
  let g := visit (A i) (Ioo_subset_Icc_self h)
  have u : shrink L / 8 * g.mass ≤ (A i).radius := by
    rw [Core.radius]
    nlinarith [show g.mass ≤ 8 * (A i).mass from m.2.1]
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (by positivity) g.positive.le) u 2) b.le
  rw [mul_pow,←mul_assoc] at v
  have p₁ : r ≤ z.1 := min_le_left _ _
  have p₂ : r ≤ 1-z.1 := min_le_right _ _
  change _ ≤ (A i).shift + (A i).radius^2*z.1 ∧
    (A i).shift + (A i).radius^2*z.1 + _ ≤ _
  constructor <;> linarith [(A i).bounded.1,(A i).fits,
    mul_le_mul_of_nonneg_right p₁ (sq_nonneg (A i).radius),
    mul_le_mul_of_nonneg_right p₂ (sq_nonneg (A i).radius)]

end Ricci5.Junction
