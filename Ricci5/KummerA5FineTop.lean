import Ricci5.KummerA5Oscillation

/-! # The Hessian and the stronger time modulus of the gradient on the small scales -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {p : Params} {c M h : ℝ} {u y : Point} {f : Fn} {n j : ℕ}

def oscFee (p : Params) := 3 * modulus p.α 1 + (2+p.a) * modulus p.α 2
def tickFee (p : Params) := (2+p.a) * modulus (1+p.α) 2

theorem oscFee_pos (p : Params) : 0 < oscFee p := by
  have := modulus_pos p.holder.pos p.holder.lt
  have := modulus_pos p.holder.pos (by linarith [p.holder.lt] : p.α < 2)
  have := p.speed; unfold oscFee; positivity
theorem tickFee_pos (p : Params) : 0 < tickFee p :=
  mul_pos (by linarith [p.speed]) (modulus_pos p.holder.next p.holder.two)

namespace Strong
variable (a : Strong p c f M)
include a

theorem fine_value (x : Box p c (level p n) u) (s : 1 ≤ j) (l : j ≤ 2)
    (b : ℝ) (d : 0 < b) (q : b ≤ level p n) :
    |wave p f b j u| ≤ amp p (level p n) M * b^(2+p.α-j) :=
  a.spatial ⟨d,q,level_le _ _,x,Or.inl le_rfl⟩ s (by omega)

theorem fine_time (x : Box p c (level p n) u) (z : Box p c (level p n) y)
    (d : 0 < h) (t : |y.1-u.1| ≤ h^2) (v : y.2 = u.2) (s : 1 ≤ j) (l : j ≤ 2) :
    |recent p f n j y - recent p f n j u| ≤
      (2+p.a) * modulus (2+p.α-j) 2 * amp p (level p n) M * h^(2+p.α-j) := by
  have g : (1:ℝ) ≤ j := by exact_mod_cast s
  have i : (j:ℝ) ≤ 2 := by exact_mod_cast l
  have w := a.amp_nn (level_pos p n)
  have e := increments (level_pos p n)
    (show 0 < 2+p.α-j by linarith [p.holder.pos]) (show 2+p.α-j < 2 by linarith [p.holder.lt])
    w (mul_nonneg p.speed.le w) d (a.fine_value z s l) (a.fine_value x s l)
    (fun _ p₁ q => a.time_step p₁ q (level_le _ _) s l x z t v)
  exact e.trans_eq (by ring)

theorem fine_tick (n : ℕ) : Terminal.Tick (patch p c (level p n)) (recent p f n 1) p.α
    (tickFee p * amp p (level p n) M) := by
  intro u x y z h d t v
  have e := a.fine_time x z d t v le_rfl (by decide)
  rw [Nat.cast_one,show 2+p.α-1 = 1+p.α by ring] at e
  exact e

theorem fine_ss (x : Box p c (level p n) u) (z : Box p c (level p n) y)
    (d : 0 < h) (t : |y.2-u.2| ≤ h) :
    |recent p f n 2 (u.1,y.2) - recent p f n 2 u| ≤
      3 * modulus p.α 1 * amp p (level p n) M * h^p.α := by
  have w := a.amp_nn (level_pos p n)
  have e := increments (level_pos p n)
    (show 0 < 2+p.α-((2:ℕ):ℝ) by push_cast; linarith [p.holder.pos])
    (show 2+p.α-((2:ℕ):ℝ) < 1 by push_cast; linarith [p.holder.lt])
    w w d (a.fine_value (x.corner z) (by decide) le_rfl) (a.fine_value x (by decide) le_rfl)
    (fun _ p₁ q => a.space_step p₁ q (level_le _ _) (by decide) (by decide) x z t)
  rw [Nat.cast_ofNat,show 2+p.α-2 = p.α by ring] at e
  exact e.trans_eq (by ring)

theorem fine_hess (n : ℕ) : Terminal.Osc (patch p c (level p n)) (recent p f n 2) p.α
    (oscFee p * amp p (level p n) M) := by
  intro u x y z h d t
  have v := (close_dist _ _).inc t
  have i := a.fine_ss x z d v.space
  have k := a.fine_time (x.corner z) z d v.time rfl (by decide) le_rfl
  rw [Nat.cast_ofNat,show 2+p.α-2 = p.α by ring] at k
  apply (abs_sub_le _ (recent p f n 2 (u.1,y.2)) _).trans
  exact (add_le_add k i).trans_eq (by unfold oscFee; ring)
end Strong

end Ricci5.Kummer.Terminal
