import Ricci5.KummerDialShell

/-! # A common slow envelope on a probe cylinder through the two terminal poles -/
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

def size (Q : Probe a) := reach L Q.t Q.x
theorem pos (Q : Probe a) : 0 < size Q := Reading.reach_pos _ _ Q.valid.regular
theorem split (Q : Probe a) : size Q = Q.focus.size + ρ Q.x := rfl

theorem spread (e : Close F.pin G.pin h) : G.size ≤ F.size + 2*h := by
  obtain ⟨a,b⟩ := (F.close G).mp e
  have d : |Mirror.q L.z F.u| ≤ F.size := by
    apply le_of_sq_le_sq _ F.pos.le
    rw [sq_abs,F.base_sq]
    linarith [F.active.2]
  have j : |Mirror.q L.z G.u| ≤ |Mirror.q L.z F.u|+h := by
    linarith [(q_lip L.z G.u F.u).trans a,
      abs_sub_abs_le_abs_sub (Mirror.q L.z G.u) (Mirror.q L.z F.u)]
  have n := e.nn
  apply le_of_sq_le_sq _ (by linarith [F.pos])
  have k := pow_le_pow_left₀ (abs_nonneg _) j 2
  rw [G.base_sq]
  nlinarith [sq_abs (Mirror.q L.z G.u),sq_abs (Mirror.q L.z F.u),
    (abs_le.mp b).1,mul_le_mul_of_nonneg_right d n,F.base_sq,sq_nonneg h,mul_nonneg F.pos.le n]

def atPoint (Q : Probe a) (m : z ∈ Convey.Zone) : Focus a :=
  Microscope.sample Q.focus Q.shift Q.radius z (Dial.Annulus.maps Q m.1)

theorem room (Q : Probe a) (m : z ∈ Convey.Zone) : (atPoint Q m).size ≤ size Q := by
  rw [split]
  refine (spread (h:=2*Q.radius) ?_).trans (by linarith [Q.large,Q.positive])
  apply (Q.focus.close (atPoint Q m)).mpr
  constructor
  · change |Microscope.angle Q.focus.u Q.radius z-Q.focus.u| ≤ _
    rw [Microscope.angle,add_sub_cancel_left,abs_mul,abs_of_pos Q.positive,mul_comm]
    exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.le.trans
      ((PiLp.norm_apply_le z.2 0).trans m.2.le)) Q.positive.le
  change |Q.shift+Q.radius^2*z.1-Q.focus.t| ≤ _
  have d : z.1 ∈ Icc 0 1 := m.1
  have v := abs_le.mp Q.delay
  rw [abs_le]
  constructor <;> nlinarith [d.1,d.2,sq_nonneg Q.radius]

end Ricci5.Spoke
