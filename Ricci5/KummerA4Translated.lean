import Ricci5.KummerA4Path

/-! # The translated drift satisfies the weighted local Hölder bound -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor

variable {p : Params} {B G A : Fn} {z c s t x y h M K r : ℝ} {u v : Point} {b χ : ℝ → ℝ}

def shifted (B : Fn) (z : ℝ) (b : ℝ → ℝ) : Fn :=
  fun u => B (u.1,b u.1+(u.2-z)) - B (u.1,b u.1)

def cost (p : Params) (M : ℝ) := 2*M+2*M*(M+1)^p.α

theorem cost_nn (p : Params) (i : 0 ≤ M) : 0 ≤ cost p M := by unfold cost; positivity

theorem Path.separation (a : Path p B z b) (d : Drift p B G M) (i : u ∈ p.strip)
    (j : v ∈ p.strip) (l : Close u v h) (k : h ≤ 1) :
    distP (u.1,b u.1) (v.1,b v.1) ≤ (M+1)*h := by
  have e := a.lip d i j
  have r : |v.1-u.1| ≤ h := l.time.trans (by nlinarith [l.nn])
  simp only [distP]
  linarith [Real.sqrt_le_iff.mpr ⟨l.nn,l.time⟩,mul_le_mul_of_nonneg_left r d.nn]

theorem Path.osc (a : Path p B z b) (d : Drift p B G M)
    (i : u ∈ p.strip) (j : v ∈ p.strip) (x : |u.2-z| ≤ 2*r)
    (g : 0 < h) (y : h ≤ r) (q : r ≤ 1) (l : Close u v h) :
    |shifted B z b v - shifted B z b u| ≤ 2*cost p M*r^(1-p.α)*h^p.α := by
  have m := d.nn
  have w := g.trans_le y
  have f := d.lip j (b v.1+(u.2-z)) (b v.1+(v.2-z))
  rw [add_sub_add_left_eq_sub,sub_sub_sub_cancel_right] at f
  have o := d.mixed i j (by positivity) (a.separation d i j l (y.trans q)) (u.2-z)
  rw [Real.mul_rpow (by positivity) g.le] at o
  have e := exchange_power g w m y p.holder.lt.le 1
  rw [sub_self,Real.rpow_zero,mul_one,Real.rpow_one] at e
  have t := Real.rpow_le_rpow_of_exponent_ge w q
    (show 1-p.α ≤ 1 by linarith [p.holder.pos])
  rw [Real.rpow_one] at t
  have f' := f.trans ((mul_le_mul_of_nonneg_left l.space m).trans e)
  have o' := o.trans (mul_le_mul_of_nonneg_left (x.trans
    (mul_le_mul_of_nonneg_left t (by norm_num))) (by positivity))
  unfold shifted
  apply (abs_sub_le _ (B (v.1,b v.1+(u.2-z))-B (v.1,b v.1)) _).trans
  rw [sub_sub_sub_cancel_right]
  apply (add_le_add f' o').trans
  have k : M+2*M*(M+1)^p.α ≤ 2*cost p M := by
    unfold cost; linarith [show 0 ≤ M*(M+1)^p.α by positivity]
  linarith only [mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ r^(1-p.α)*h^p.α)]

theorem Path.localF (a : Path p B z b) (d : Drift p B G M) :
    LocalF p z (shifted B z b) 1 (2*cost p M) := by
  intro u i
  have n := cost_nn p d.nn
  have g := i.pos
  have m := d.nn
  have k : Bdd (window p z u) (shifted B z b) (cost p M*p.ρ z u^(1:ℝ)) := by
    intro v w
    have l := d.lip w.1 (b v.1) (b v.1+(v.2-z))
    rw [add_sub_cancel_left] at l
    rw [Real.rpow_one]
    exact (l.trans (mul_le_mul_of_nonneg_left (i.box w).space m)).trans (by
      unfold cost; nlinarith [show 0 ≤ M*(M+1)^p.α*p.ρ z u by positivity])
  exact ⟨k.mono (by gcongr; linarith),osc_from_short g n p.holder.pos.le k
    (fun _ v _ w _ h y => a.osc d v.1 w.1 (i.box v).space h y i.dup)⟩

end Anchor

end Ricci5.Kummer.Terminal
