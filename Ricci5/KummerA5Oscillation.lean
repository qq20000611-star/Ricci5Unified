import Ricci5.KummerA5FineRate

/-! # Summation of increments at an arbitrary parabolic separation -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {p : Params} {c b r A B M x k h : ℝ} {u y : Point} {f : Fn} {j : ℕ}

theorem increments {F G : ℝ → ℝ} (d : 0 < r) (s : 0 < x) (l : x < k)
    (m : 0 ≤ A) (n : 0 ≤ B) (t : 0 < h)
    (a : ∀ b, 0 < b → b ≤ r → |F b| ≤ A * b^x)
    (v : ∀ b, 0 < b → b ≤ r → |G b| ≤ A * b^x)
    (e : ∀ b, 0 < b → b ≤ r → |F b-G b| ≤ B * b^(x-k) * h^k) :
    |(∑' i, F (scale r i)) - ∑' i, G (scale r i)| ≤
      (2*A+B) * (modulus x k * h^x) := by
  have sum (g : ℝ → ℝ) (b : ∀ z, 0 < z → z ≤ r → |g z| ≤ A*z^x) :
      Summable (fun i => g (scale r i)) :=
    (geo_paid d s m fun i => b _ (scale_pos d i) (scale_le d i)).1
  rw [←(sum F a).tsum_sub (sum G v)]
  apply abs_series
  intro z
  apply le_trans _ (mul_le_mul_of_nonneg_left (crossing_sum d s l t z)
    (by positivity : 0 ≤ 2*A+B))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have q := scale_pos d i
  have r₁ := scale_le d i
  simp only [crossing,fine,coarse]
  split
  · simp only [mul_zero,add_zero]
    apply ((abs_sub _ _).trans (add_le_add (a _ q r₁) (v _ q r₁))).trans
    rw [←two_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right n) (by positivity)
  rw [zero_add,neg_sub]
  apply (e _ q r₁).trans
  rw [mul_assoc,mul_comm _ (h^k)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

def amp (p : Params) (r M : ℝ) := sharpCost p * M * r^(p.γ-p.α)

namespace Strong
variable (a : Strong p c f M)
include a

theorem amp_nn (pR : 0 < r) : 0 ≤ amp p r M :=
  mul_nonneg (mul_nonneg (sharpCost_pos p).le a.nn) (by positivity)

theorem space_step (d : 0 < b) (s : b ≤ r) (v : r ≤ p.base) (l : 1 ≤ j) (q : j ≤ 3)
    (x : Box p c r u) (z : Box p c r y) (g : |y.2-u.2| ≤ h) :
    |wave p f b j (u.1,y.2)-wave p f b j u| ≤
      amp p r M * b^(2+p.α-j-1) * h^((1:ℝ)) := by
  have m := a.amp_nn (d.trans_le s)
  have t : Terminal.Bdd (patch p c r) (wave p f b (j+1))
      (amp p r M * b^(2+p.α-j-1)) := by
    intro y i
    rw [sub_sub,←Nat.cast_succ]
    exact a.spatial ⟨d,s,v,i,Or.inl le_rfl⟩ (by omega) (by omega)
  rw [Real.rpow_one]
  exact ((rect_patch p c r).space x z
    (fun t _ => (of_bounded a.data).wave_space d j t) t).trans
      (mul_le_mul_of_nonneg_left g (by positivity))

theorem time_step (d : 0 < b) (s : b ≤ r) (v : r ≤ p.base) (l : 1 ≤ j) (q : j ≤ 2)
    (x : Box p c r u) (z : Box p c r y) (g : |y.1-u.1| ≤ h^2) (w : y.2 = u.2) :
    |wave p f b j y-wave p f b j u| ≤
      p.a * amp p r M * b^(2+p.α-j-2) * h^((2:ℝ)) := by
  have m := a.amp_nn (d.trans_le s)
  have t : Terminal.Bdd (patch p c r) (waveT p f b j) (p.a * amp p r M * b^(p.α-j)) :=
    fun _ i => a.temporal ⟨d,s,v,i,Or.inl le_rfl⟩ l q
  have e := (rect_patch p c r).time x z
    (fun x t _ => ((of_bounded a.data).wave_time d j t x).hasDerivWithinAt) t
  have := p.speed
  rw [Real.rpow_two,show 2+p.α-j-2 = p.α-j by ring]
  rw [w,Prod.mk.eta] at e
  exact e.trans (mul_le_mul_of_nonneg_left g (by positivity))
end Strong

end Ricci5.Kummer.Terminal
