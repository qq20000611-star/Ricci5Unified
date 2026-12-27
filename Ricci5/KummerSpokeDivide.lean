import Ricci5.KummerSpokeStroke

/-! # Separation of the fast and slow observation regimes -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spoke

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
open Kummer.Terminal Terminal.Mirror
open Microscope (Grid Focus phase actual atTime angle HasOrder sampleSlot)
open Pencil (Stroke)
open Tracking
variable {T : ℝ} {f : Focus a} {H : ∀ i, Focus (B i)} {σ δ : ℕ → ℝ} {v w : Stroke}
    {o : Spin} {N : ℕ} {u : Slot}
open Dial.Annulus (time place plane)
open BaseMetric (lateral)
open Reading (reach)
variable {F G : Focus a} {P : ∀ i, Probe (B i)} {Q : Probe a}
   {y : Y} {K h : ℝ} {q : C2} {X : ℕ → C2}

open Outer (physical)
open Reading (shrink)
def Wide (p : Ultrafilter ℕ) (P : ∀ i, Probe (B i)) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in p, size (P i)^2 / (P i).radius ≤ K

theorem width (Q : Probe a) (b : Q.focus.extent / Q.radius < K) :
    size Q^2 / Q.radius ≤ 2*(K/L.r + physical.R*(shrink L)⁻¹) := by
  have s := Q.positive
  have v := L.ap.pos
  have h : Q.focus.size^2 / Q.radius ≤ K/L.r := by
    rw [Q.focus.length] at b
    rw [div_le_div_iff₀ s v]
    linarith only [(div_lt_iff₀ s).mp b]
  have m : ρ Q.x ^ 2 / Q.radius ≤ physical.R*(shrink L)⁻¹ := by
    rw [pow_two,mul_div_assoc]
    exact mul_le_mul (physical.dist_bound Q.x) ((div_le_iff₀ s).mpr Q.scale)
      (div_nonneg Q.valid.regular.le s.le) (by linarith [physical.size])
  rw [split]
  refine (div_le_div_of_nonneg_right
    (show (Q.focus.size + ρ Q.x)^2 ≤ 2*(Q.focus.size^2 + ρ Q.x^2) by
      linarith [sq_nonneg (Q.focus.size-ρ Q.x)]) s.le).trans ?_
  rw [mul_div_assoc,add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add h m) (by norm_num)

theorem divide (p : Ultrafilter ℕ) (P : ∀ i, Probe (B i)) :
    Tendsto (fun i => Dial.Annulus.factor (P i)) p (𝓝 0) ∨ Wide p P := by
  rcases Microscope.split_scales p (fun i => (P i).focus.extent) (fun i => (P i).radius)
    (Eventually.of_forall fun i => (P i).focus.long) (Eventually.of_forall fun i => (P i).positive)
    with h|⟨s,b,t⟩
  · exact Or.inl h
  right
  have d := t.eventually (gt_mem_nhds (lt_add_one s))
  have := L.ap.pos
  have u := Reading.shrink_pos L
  have v : 0 < physical.R := by linarith [physical.size]
  exact ⟨2*((s+1)/L.r + physical.R*(shrink L)⁻¹),by positivity,d.mono fun i h => width (P i) h⟩

end Ricci5.Spoke
