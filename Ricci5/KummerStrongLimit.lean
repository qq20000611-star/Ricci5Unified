import Ricci5.KummerStrongSplit

/-! # Decay after trading five factors of the additional weight -/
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

theorem identity (Q : Probe a) :
    exposure Q / share Q =
      Spoke.constant L * root a.l * size Q ^ 486 * (share Q * ratio Q)^4 := by
  rw [div_eq_iff (share_pos Q).ne',Spoke.expense,
    show a.l^2 = root a.l^6 by rw [show (6:ℕ) = 3*2 from rfl,pow_mul,cube a.small]]
  change _ = Spoke.constant L * root a.l * size Q ^ 486 *
    (root a.l * size Q ^ 300 * ratio Q)^4 * (root a.l * size Q ^ 300)
  ring

theorem cancel {g : ℕ → ℝ}
    (d : Tendsto (fun i => g i / share (W i)) p (𝓝 0)) :
    Tendsto g p (𝓝 0) := by
  have u := d.mul (shares run W)
  rw [zero_mul] at u
  exact u.congr' (Eventually.of_forall fun i => div_mul_cancel₀ _ (share_pos (W i)).ne')

theorem thin (t : Tendsto (fun i => share (W i) * ratio (W i)) p (𝓝 r)) :
    Tendsto (fun i => exposure (W i) / share (W i)) p (𝓝 0) := by
  obtain ⟨s,d⟩ := Wide.size_limit p W
  have l := ((vanishes.comp run.small).const_mul (Spoke.constant L))
    |>.mul (d.pow 486) |>.mul (t.pow 4)
  rw [mul_zero,zero_mul,zero_mul] at l
  exact l.congr' (Eventually.of_forall fun i => (identity (W i)).symm)

theorem light (t : Tendsto (fun i => share (W i) * ratio (W i)) p (𝓝 r)) :
    Tendsto (fun i => small (W i) / share (W i)) p (𝓝 0) := by
  obtain ⟨s,_,d⟩ := Wide.radius p W
  have l := (thin run W t).mul (d.pow 2)
  rw [zero_mul] at l
  apply l.congr'
  filter_upwards with i
  rw [Spoke.restore,div_mul_eq_mul_div]

end Ricci5.Strong
