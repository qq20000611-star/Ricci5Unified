import Ricci5.KummerMainTimeLift

/-! # Exact integer weight of the lower-order heat correction -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Drift
variable {p : Params} {b : Pattern} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi}
  {c q r t M N : ℝ} {U V : Jet} {u v : Point}

variable {H : Chain} {D : Set Point}

def liftPrice (p : Params) (M N : ℝ) := 2*price p M N + (2*fullPrice p M + p.a*(2*price p M N))

theorem lift_nn (p : Params) (m : 0 ≤ M) (n : 0 ≤ N) : 0 ≤ liftPrice p M N := by
  have := p.speed
  have := fullPrice_nn p m
  unfold liftPrice price
  positivity

theorem lag_full (a : Caloric p H) (d : 0 < r) (m : 0 ≤ M) (n : 0 ≤ N)
    (s : Rect p D) (w : ∀ u ∈ D, |u.1-p.T| ≤ N*r^2)
    (g : ∀ j : ℕ, j ≤ 4 → Bdd D (H j) (M*r^(q-j))) :
    Full D (liftTime p H) p.α (q+2) r (liftPrice p M N) := by
  have z := p.speed
  have l := fullPrice_nn p m
  have v : Source D (H 0) p.α (q+2-2) r (2*fullPrice p M) := by
    rw [add_sub_cancel_right]
    exact (a.full d m s g).value d l s a.classical
  exact (lag_partial a d m n s w g).complete d (by unfold price; positivity)
    v (by positivity) (fun x _ => congrFun (lift_heat _ _) x)

theorem lag_global (a : SmoothHeat p H) (g : ∀ j, periodic p (H j)) :
    ∃ M : ℝ, 0 ≤ M ∧ GlobalU p (liftTime p H) M := by
  obtain ⟨C,d,j⟩ := a.global_bound g 4
  have n := (sub_pos.mpr p.span).le
  refine ⟨_,lift_nn p d.le n,?_⟩
  have w (u : Point) (h : u ∈ p.strip) : |u.1-p.T| ≤ (p.T-p.t₀)*1^2 := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h.2),one_pow,mul_one]
    exact sub_le_sub_left h.1 _
  have e := lag_full (q:=0) a.toCaloric zero_lt_one d.le n (rect_strip p) w
    (fun k l => by simpa only [Real.one_rpow,mul_one] using j k l)
  simpa only [zero_add,GlobalU] using e.lower zero_lt_one le_rfl (lift_nn p d.le n)
    (by norm_num : (0:ℝ) ≤ 0+2)

theorem previous_eq (p : Params) : (previous p:ℝ)+2 = (p.k:ℝ) := by
  have h : previous p + 2 = p.k := by unfold Params.k; have := previous_add p; omega
  exact_mod_cast h

theorem lag_local (p : Params) (e : b.atEvent c) :
    ∃ M : ℝ, 0 ≤ M ∧ LocalU p c (liftTime p (profile p b)) p.k M := by
  have a := profile_smooth p b
  obtain ⟨C,d,g⟩ := a.orders (vanish p e)
  have s := lift_nn p d.le zero_le_one
  refine ⟨_,mul_nonneg s (by positivity : 0 ≤ (2:ℝ)^(p.k:ℝ)),local_of_boxes s ?_⟩
  intro r i l
  rw [← previous_eq]
  exact lag_full a.toCaloric i d.le zero_le_one (rect_patch _ _ _)
    (fun _ h => by rw [one_mul]; exact h.time)
    (fun j v => g j (by have := previous_large p; omega) i l)

def correction (p : Params) (b : Pattern) := liftTime p (profile p b)

theorem correction_regular (p : Params) (b : Pattern) :
    Regular p b (correction p b) p.k := by
  have k := (profile_regular p b)
  have a := lift_classical (profile_smooth p b).toCaloric
  have g := lag_global (profile_smooth p b) (fourier_periodic _ _ _)
  obtain ⟨M,d,j⟩ := g
  refine ⟨⟨a,?_,j.cont d a .v⟩,?_,⟨M,d,j⟩,collect_both fun _ e => lag_local p e⟩
  · intro t ht x
    exact congrArg ((t-p.T)* ·) (k.forward.circ t ht x)
  intro y u h
  exact congrArg ((u.1-p.T)* ·) (k.sym y u h)

theorem correction_heat (p : Params) (b : Pattern) :
    heat p (correction p b) = profile p b 0 := lift_heat _ _

end Drift

end Ricci5.Kummer.Main
