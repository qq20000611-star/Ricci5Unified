import Ricci5.KummerMainLeading

/-! # Event-subtracted physical drift at scale one and in each event window -/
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

variable {B G : Fn} {D : Set Point}

structure Speed (p : Params) (B : Fn) (M : ℝ) : Prop where
  nn : 0 ≤ M
  odd : oddOn p B
  circ : periodic p B
  bound : Bdd p.strip B M
  lip : ∀ u ∈ p.strip, ∀ v ∈ p.strip, |B v-B u| ≤ M*distP u v

theorem from_drift (a : Anchor.Drift p B G M)
    (w : ∀ x, ∀ t ∈ p.I, ∀ y ∈ p.I, |B (y,x)-B (t,x)| ≤ M*Real.sqrt |y-t|) :
    Speed p B M := by
  refine ⟨a.nn,a.odd,a.per,a.bound,fun u h v k => ?_⟩
  rw [distP,mul_add]
  exact (abs_sub_le _ (B (v.1,u.2)) _).trans
    (add_le_add (a.lip k _ _) (w u.2 _ h _ k))

theorem lip_source {f : Fn} (m : 0 ≤ M) (d : 0 < r)
    (k : Bdd D f (M*r^(1:ℝ)))
    (w : ∀ u ∈ D, ∀ v ∈ D, |f v-f u| ≤ M*distP u v) :
    Source D f p.α 1 r (2*M) := by
  refine ⟨k.mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    osc_from_short d m p.holder.pos.le k ?_⟩
  intro u i v j h e g t
  have a := exchange_power e d (by positivity : 0 ≤ 2*M) g p.holder.lt.le 1
  rw [sub_self,Real.rpow_zero,mul_one,Real.rpow_one] at a
  apply (w u i v j).trans
  rw [mul_right_comm] at a
  have l := mul_le_mul_of_nonneg_left t.dist m
  linarith only [l,a]

namespace Speed
variable (a : Speed p B M)
include a

theorem global : GlobalF p B (2*M) :=
  (lip_source (p:=p) a.nn zero_lt_one (by simpa using a.bound) a.lip).unit _

def atCenter (p : Params) (B : Fn) (c : ℝ) : Fn := fun _ => B (p.T,c)

theorem diff (x : Centre p c u) :
    Source (window p c u) (B - atCenter p B c) p.α 1 (p.ρ c u) (2*(4*M)) := by
  have := a.nn
  refine lip_source (by positivity) x.pos ?_ ?_
  · intro v j
    rw [Real.rpow_one]
    have e := mul_le_mul_of_nonneg_left (x.box j).near.dist a.nn
    apply (a.lip _ p.last v j.1).trans
    exact e.trans_eq (by ring)
  intro v i w j
  simp only [Pi.sub_apply,atCenter,sub_sub_sub_cancel_right]
  exact (a.lip v i.1 w j.1).trans (mul_le_mul_of_nonneg_right (by linarith)
    (by unfold distP; positivity))

theorem local_cost (x : Centre p c u) :
    Source (window p c u) B p.α 0 (p.ρ c u) (2*M) := by
  have h := x.pos
  have m := a.nn
  have k := x.dup
  have b : 1 ≤ p.ρ c u ^ (0-p.α) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge h k
      (by linarith [p.holder.pos] : 0-p.α ≤ 0)
  refine ⟨?_,((a.global.osc).restrict fun _ j => j.1).mono ?_⟩
  · rw [Real.rpow_zero,mul_one]
    exact a.global.sup.restrict fun _ j => j.1
  exact le_mul_of_one_le_right (by positivity) b

end Speed

end Drift

end Ricci5.Kummer.Main
