import Ricci5.KummerRescalingExtract

/-! # Bounds at every point of an enlarged core observation -/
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

theorem core (C : ∀ i, Core (W₀.index i)) (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) :
    ∃ r, Anchor W₀ 1 (fun i => (C i).shift) (fun i => (C i).radius)
      (fun i => (C i).u) (fun i => (C i).gain c) z r := by
  let σ := fun i => (C i).shift
  let δ := fun i => (C i).radius
  let θ := fun i => (C i).u
  let R := mass W₀ σ δ θ z
  have b : ∀ᶠ i in p, (C i).mass/8 ≤ R i ∧ R i ≤ 8*(C i).mass ∧
      clock L σ δ θ z i ≤ 2*(C i).clockSize := by
    filter_upwards [small_all W₀] with i j
    have k : 4*(C i).radius ≤ (C i).focus.extent := by
      have l : shrink L ≤ 1/32 := min_le_left _ _
      have g : 4*(C i).mass ≤ (C i).focus.extent := j (C i).focus
      rw [Core.radius]
      nlinarith [(C i).positive]
    exact small_move (f:=(C i).focus) h d (C i).admits k
  have k : Timed p 1 (time W₀) σ δ z :=
    ⟨Eventually.of_forall fun i => (C i).admits.pos,h,(joint_snd.eventually
      self_mem_nhdsWithin).mono fun y e => (C y.1).maps e⟩
  apply extract (θ:=θ) one_pos k
  · refine ⟨8/shrink L,div_pos (by norm_num) (shrink_pos L),?_⟩
    filter_upwards [b] with i j
    change R i ≤ 8/shrink L * (shrink L*(C i).mass)
    rw [←mul_assoc,div_mul_cancel₀ _ (shrink_pos L).ne']
    exact j.2.1
  · refine ⟨8*shrink L,?_⟩
    filter_upwards [b] with i j
    change shrink L*(C i).mass ≤ _ * R i
    nlinarith [mul_le_mul_of_nonneg_left j.1 (shrink_pos L).le]
  refine ⟨8*(2:ℝ)^(c+1),?_⟩
  filter_upwards [b] with i j
  rw [mul_div_assoc]
  exact Optics.cost (r:=clock L σ δ θ z i) (C₀:=8) (C₁:=2) e (C i).positive.le (C i).clock_pos (Real.sqrt_nonneg _) (positive W₀ σ δ θ z i)
    (by change (C i).mass ≤ 8 * R i; linarith [j.1]) j.2.2 (by norm_num)

end Ricci5.Rescaling
