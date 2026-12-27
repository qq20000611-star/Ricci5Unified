import Ricci5.KummerA5Average

/-! # Wave and single-edge estimates through the first two orders beyond the jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def exponent (p : Params) (j : ℕ) := p.w - (j : ℝ)

def expense (p : Params) (c ε : ℝ) :=
  upto (p.k+2) (fun w =>
    fee p c ε (jet K w) / μ₀ + p.a * (fee p c ε (jet R w) / μ₀))

theorem expense_pos (p : Params) (c ε) : 0 < expense p c ε := upto_pos _ _

variable {p : Params} {c r b ε M : ℝ} {f : Fn} {u : Point} {j : ℕ}

theorem expense_le (q : 0 < ε) (p : Params) (c : ℝ) (l : j ≤ p.k+2) :
    fee p c ε (jet K (sp j)) / μ₀ ≤ expense p c ε ∧
    p.a * (fee p c ε (jet R (sp j)) / μ₀) ≤ expense p c ε := by
  have t := upto_le (k:=p.k+2) (w:=sp j) (fun w =>
    fee p c ε (jet K w) / μ₀ + p.a * (fee p c ε (jet R w) / μ₀)) (by simpa)
  have s := mass_pos
  exact ⟨(le_add_of_nonneg_right (mul_nonneg p.speed.le
    (div_nonneg (fee_nn q _ _ _) s.le))).trans t,
    (le_add_of_nonneg_left (div_nonneg (fee_nn q _ _ _) s.le)).trans t⟩

theorem exponent_low (l : j ≤ p.k) : 0 < exponent p j :=
  sub_pos.mpr (lt_of_le_of_lt (by exact_mod_cast l) p.k_lt)
theorem exponent_high (l : p.k < j) : exponent p j < 0 :=
  sub_neg.mpr (p.w_lt.trans_le (by exact_mod_cast l))
theorem exponent_next (p : Params) (j : ℕ) :
    exponent p (j+1) = exponent p j - 1 := by simp only [exponent,Nat.cast_succ]; ring
theorem exponent_two (p : Params) (j : ℕ) :
    exponent p (j+2) = p.γ - j := by unfold exponent Params.γ; push_cast; ring

namespace Input₁
variable (a : Input₁ p c ε f M)
include a

theorem wave_bound (g : Region p c ε b r u) (l : j ≤ p.k+2) :
    |wave p f b j u| ≤ expense p c ε * M * r^p.γ * b^((2:ℝ)-j) := by
  have d := g.pos
  have h := g.rad
  have v := mass_pos
  have m := a.nn
  rw [wave,piece,sp_degree,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < b^2 / μ₀),
    abs_of_pos (by positivity : 0 < (b^j)⁻¹)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (a.average g (bandK.all (sp j))) (by positivity)) (by positivity)).trans
  calc
    _ = (fee p c ε (jet K (sp j)) / μ₀) * M * r^p.γ * b^((2:ℝ)-j) := by
      rw [Real.rpow_sub d,Real.rpow_two,Real.rpow_natCast]; ring
    _ ≤ _ := by have := (expense_le a.radius p c l).1; gcongr

theorem at_scale (d : 0 < b) (v : b ≤ p.base) (s : Box p c b u) (l : j ≤ p.k+2) :
    |wave p f b j u| ≤ expense p c ε * M * b^exponent p j := by
  have h := a.wave_bound ⟨d,le_rfl,v,s,Or.inr rfl⟩ l
  rwa [mul_assoc _ (b^p.γ),←Real.rpow_add d,
    show p.γ + (2-(j:ℝ)) = exponent p j by unfold Params.γ exponent; ring] at h

theorem rim_bound (d : 0 < b) (v : b ≤ p.base) (s : Box p c b u) (l : j ≤ p.k+2) :
    |rim p f b j u| ≤ expense p c ε * M * b^exponent p (j+2) := by
  have i := mass_pos
  have t := p.speed
  have m := a.nn
  have h := a.average (b:=b) (r:=b) ⟨d,le_rfl,v,s,Or.inr rfl⟩ (bandR.all (sp j))
  rw [rim,abs_mul,abs_mul,abs_div,abs_of_pos i,abs_of_pos (by positivity : 0 < (b^j)⁻¹),
    abs_of_pos t]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h i.le) (by positivity)) t.le).trans
  calc
    _ = p.a * (fee p c ε (jet R (sp j)) / μ₀) * M * b^exponent p (j+2) := by
      rw [exponent_two,Real.rpow_sub d,Real.rpow_natCast]; ring
    _ ≤ _ := by have := (expense_le a.radius p c l).2; gcongr
end Input₁

end Ricci5.Kummer.Terminal
