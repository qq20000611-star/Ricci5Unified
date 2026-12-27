import Ricci5.KummerFeedbackSignal
import Ricci5.KummerEchoLimits

/-! # A doubled cylinder for the actual parabolic scale -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Depot

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics Rescaling
open Reading Panel CapLens
open ALE (Spin)
open PeriodFrame (magnitude)
open Microscope (angle atTime Grid Focus)
open AxialFamily (patch fits)
open Tracking (Track)
variable [FlatShape] {L : Setup} {n : ℕ} {p : Ultrafilter ℕ} {c : ℝ} {e : 0 ≤ c+1}
    {σ θ δ g R : ℕ → ℝ} {z y : Y} {T r t u α : ℝ} {b : Bool} {i : ℕ} {j : J}
    {v : Spin} {i₀ : Tip} {d₀ : Bool}
variable {w : GroupData (L:=L) e p n}
variable (m : Anchor w T σ δ θ g z r)

open Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos)
variable {A : Stage L} {F G : Focus A}
    {B : ℕ → Stage L} {H : ∀ i, Focus (B i)} {s : ℝ}

def radius (F : Focus A) := 2*F.mass
def start (F : Focus A) := Reading.start A.T (radius F) F.t
def weight (c : ℝ) (F : Focus A) := F.mass / F.size^(c+1)

theorem pos (F : Focus A) : 0 < radius F := mul_pos (by norm_num) F.positive
theorem weight_pos (c : ℝ) (F : Focus A) : 0 < weight c F :=
  div_pos F.positive (Real.rpow_pos_of_pos F.pos _)

theorem admits (h : Tendsto (fun i => (B i).l) p (𝓝[>] 0)) (H : ∀ i, Focus (B i)) :
    ∀ᶠ i in p, Admits (B i).T (radius (H i)) (H i).t := by
  have j : Tendsto (fun i => (H i).mass) p (𝓝 0) :=
    squeeze_zero (fun i => (H i).positive.le)
      (fun i => le_div_self (H i).positive.le (H i).long (by linarith [(H i).short]))
      (Microscope.Grid.inner H h)
  have b := ((j.const_mul 2).pow 2).const_mul 2
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at b
  filter_upwards [b.eventually (ge_mem_nhds (show 0 < duration L * (3/4)
    by have := duration_pos L; positivity))] with i k
  exact ⟨pos _,k.trans (B i).late,(H i).time⟩

theorem move (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2)
    (g : Admits A.T (radius F) F.t) (k : 8*F.mass ≤ F.extent) :
    let b := Microscope.sample F (start F) (radius F) z (g.maps h)
    F.mass/8 ≤ b.mass ∧ b.mass ≤ 8*F.mass ∧ b.size ≤ 2*F.size ∧ F.extent/2 ≤ b.extent := by
  intro b
  have t : 4*radius F ≤ F.extent := by unfold radius; linarith
  obtain ⟨l,u,j⟩ := small_move h d g t
  refine ⟨l,u,j,?_⟩
  have a : Close F.pin b.pin (2*radius F) := by
    rw [Focus.close]
    constructor
    · change |F.u + radius F*z.2 0 - F.u| ≤ _
      rw [add_sub_cancel_left,abs_mul,abs_of_pos g.pos,mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le _ _).trans d)) g.pos.le
    change |Reading.start A.T (radius F) F.t+(radius F)^2*z.1-F.t| ≤ _
    have m : 0 ≤ z.1 ∧ z.1 ≤ 1 := h
    rw [abs_le]
    constructor <;> nlinarith [g.left,g.right,mul_nonneg (sq_nonneg (radius F)) m.1,
      mul_le_of_le_one_right (sq_nonneg (radius F)) m.2]
  exact (F.comparable_extent b a (by linarith [g.pos])).1

end Ricci5.Depot
