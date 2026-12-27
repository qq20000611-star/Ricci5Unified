import Ricci5.KummerA2Reconstruction

/-! # Small-scale remainder estimates with the correct two different radius weights -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def restCost := packetCost + 64 * rebuildCost
theorem restCost_pos : 0 < restCost :=
  add_pos packetCost_pos (mul_pos (by norm_num) rebuildCost_pos)

variable {r : Radius} {T a θ M p q t : ℝ} {F : Field} {w : Word}

namespace Weighted
variable (f : Weighted r T a θ M F)
include f

theorem localRate (v : 0 < t) (l : degree w ≤ 5)
    (u : 0 < p) (e : p ≤ 2) (j : p + q = orders 3 θ w)
    (h : ∀ b, 0 < b → ∀ z : Y, r.ρ z.2 + b ≤ 8*t →
      |piece b F w z| ≤ packetCost*M*t^p*b^q) :
    RateOn (r.band (4*t)) (remainder r F) w q (restCost*M*t^p) := by
  intro b d z x
  have m := f.nn
  have c := restCost_pos
  change r.ρ z.2 ≤ 4*t at x
  rcases le_or_gt b (4*t) with g|g
  · have a₁ := h b d z (by linarith)
    have a₂ := f.graded w l b d z
    rw [←j,Real.rpow_add d] at a₂
    have y := (Real.rpow_le_rpow d.le (show b ≤ 8*t by linarith) u.le).trans (eight_bound e v)
    have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right y
      (show 0 ≤ b^q by positivity)) (mul_nonneg rebuildCost_pos.le m)
    change |piece b F w z - reconstruction r F b w z| ≤ _
    apply (abs_sub _ _).trans
    apply (add_le_add a₁ (a₂.trans k)).trans_eq
    unfold restCost; ring
  rw [rest_in d f.rough.data (x.trans_lt g),abs_zero]
  positivity

theorem restValue (v : 0 < t) :
    RateOn (r.band (4*t)) (remainder r F) [] 2 (restCost*M*t^(1+θ)) := by
  apply f.localRate v (by decide) f.exp.source f.exp.theta.two.le (by simp [orders]; ring)
  intro b d z j
  simpa only [degree_nil,Nat.cast_zero,sub_zero] using f.piece_size (w:=[]) (by decide) d v j

theorem restSpace (v : 0 < t) (s : HasSpace w) (l : degree w ≤ 5) :
    RateOn (r.band (4*t)) (remainder r F) w (orders 2 a w) (restCost*M*t^(1+θ-a)) :=
  f.localRate v l f.exp.weight (by linarith [f.exp.pos,f.exp.lt])
    (by simp only [orders,Nat.cast_ofNat]; ring) (fun _ d _ j => f.piece_space s l d v j)
end Weighted

end Ricci5.Kummer.AxisHeat
