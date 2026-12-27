import Ricci5.KummerStrongCore

/-! # Dichotomy at the smaller nonlinear radius -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Strong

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
variable [FlatShape] {L : Setup} {a : Stage L} {U V : Tensor}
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

variable (run : Parcel.Run L c p) (A : ∀ n, RingAt (run.index n))
  (W : ∀ n, Probe (run.index n)) (R : ∀ n, Core (run.index n))

open Spoke (Wide size ratio small exposure)
open Outer (physical)

def share (Q : Probe a) := shrink (.inl Q)
theorem share_pos (Q : Probe a) : 0 < share Q := pos _

theorem shares : Tendsto (fun i => share (W i)) p (𝓝 0) := by
  obtain ⟨s,k⟩ := Wide.size_limit p W
  have d := (vanishes.comp run.small).mul (k.pow 300)
  rw [zero_mul] at d
  exact d

theorem bound (Q : Probe a) (b : Q.focus.extent * share Q / Q.radius < K)
    (m : share Q < 1) :
    share Q * ratio Q ≤ 2*(K/L.r + physical.R*(Reading.shrink L)⁻¹) := by
  have h := share_pos Q
  have d : Q.focus.extent / Q.radius < K / share Q := by
    rw [lt_div_iff₀ h,div_mul_eq_mul_div]
    exact b
  have x := Reading.shrink_pos L
  have v : 0 < physical.R := by linarith [physical.size]
  apply (mul_le_mul_of_nonneg_left (Spoke.width Q d) h.le).trans
  rw [mul_left_comm, mul_add,←mul_div_assoc, mul_div_cancel₀ _ h.ne']
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_of_le_one_left (by positivity) m.le)) (by norm_num)

theorem cases_radius :
    Tendsto (fun i => Dial.Annulus.factor (W i) / share (W i)) p (𝓝 0) ∨
    ∃ r, Tendsto (fun i => share (W i) * ratio (W i)) p (𝓝 r) := by
  rcases Microscope.split_scales p (fun i => (W i).focus.extent * share (W i))
    (fun i => (W i).radius)
    (Eventually.of_forall fun i => mul_pos (W i).focus.long (share_pos (W i)))
    (Eventually.of_forall fun i => (W i).positive) with h|⟨s,_,t⟩
  · left
    apply h.congr'
    filter_upwards with i
    rw [Dial.Annulus.factor, div_div]
  right
  have d := t.eventually (gt_mem_nhds (lt_add_one s))
  have y := (shares run W).eventually (gt_mem_nhds one_pos)
  obtain ⟨r,_,g⟩ := ultra_compact (p:=p) (u:=fun i => share (W i) * ratio (W i))
    (isCompact_Icc (a:=0) (b:=2*((s+1)/L.r + physical.R*(Reading.shrink L)⁻¹)))
    ((d.and y).mono fun i k =>
      ⟨mul_nonneg (share_pos (W i)).le (div_nonneg (sq_nonneg _) (W i).positive.le),
        bound (W i) k.1 k.2⟩)
  exact ⟨r,g⟩

end Ricci5.Strong
