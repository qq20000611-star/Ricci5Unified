import Ricci5.KummerB3Integration

/-!
# Terminal gain and the logarithm

It suffices to require m(p−1) ≥ 6. Indeed then A ≤ const · ρ^m L,
so even the two differentiated core errors are of order ρ^(2m).
-/
noncomputable section
open Real Set
namespace Ricci5.Kummer.Projection

structure Terminal where
  p : ℝ
  m : ℝ
  α : ℝ
  β : ℝ
  C : ℝ
  power : 1 < p
  order : 1 ≤ m
  large : 6 ≤ m*(p-1)
  holder : 0 < α
  exponent : α < 1
  positive : 0 < β
  small : β < 1
  room : (m-1/2)*α < 1-β
  unit : 1 ≤ C

theorem admissible (p β C : ℝ) (hp : 1 < p) (hb : β ∈ Ioo (0:ℝ) 1) (hc : 1 ≤ C) :
    ∃ t : Terminal, t.p = p ∧ t.β = β ∧ t.C = C ∧ ∃ m : ℕ, t.m = m := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (6/(p-1)))
  have hm := (le_max_left _ _).trans hn.le
  have hn' := (div_le_iff₀ (by linarith : 0 < p-1)).mp ((le_max_right _ _).trans hn.le)
  have k : 0 < (n:ℝ) - 1/2 := by linarith
  obtain ⟨α,hα,hα'⟩ := exists_between (lt_min zero_lt_one (div_pos (sub_pos.mpr hb.2) k))
  have r := (lt_div_iff₀' k).mp (lt_min_iff.mp hα').2
  exact ⟨⟨p,n,α,β,C,hp,hm,hn',hα,(lt_min_iff.mp hα').1,hb.1,hb.2,r,hc⟩,
    rfl,rfl,rfl,n,rfl⟩

namespace Terminal
variable (t : Terminal) {w : Scales} {ρ : ℝ}

def loss := (t.m-1/2)*t.α
def target := 2*t.m-1+t.β
def slack := 1-t.β-t.loss
def amplitude := t.C^t.p*t.C^3
def coeff := 4*t.C^3 + t.C^4 + t.C^2*t.amplitude + t.amplitude^2 +
  2*t.C*t.amplitude + t.C^2
def logCoeff := 1 + log t.C + (t.m+1/2)/t.slack
def bound := t.coeff*t.logCoeff

theorem cpos : 0 < t.C := lt_of_lt_of_le zero_lt_one t.unit
theorem mpos : 0 < t.m := lt_of_lt_of_le zero_lt_one t.order
theorem amp_pos : 0 < t.amplitude := by have := t.cpos; unfold amplitude; positivity
theorem slack_pos : 0 < t.slack := sub_pos.mpr t.room
theorem loss_pos : 0 < t.loss :=
  mul_pos (by linarith [t.order]) t.holder
theorem target_gt : t.α < t.target := by
  unfold target; linarith [t.order,t.exponent,t.positive]
theorem target_pos : 0 < t.target := t.holder.trans t.target_gt
theorem coeff_pos : 0 < t.coeff := by
  have := t.cpos
  have := t.amp_pos
  unfold coeff; positivity
theorem logCoeff_pos : 0 < t.logCoeff := by
  have := log_nonneg t.unit
  have := t.slack_pos
  have := t.mpos
  unfold logCoeff; positivity
theorem bound_pos : 0 < t.bound := mul_pos t.coeff_pos t.logCoeff_pos

structure At (w : Scales) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  small : ρ ≤ 1
  lower : ρ^(t.m+1/2) ≤ t.C*w.a
  upper : w.a ≤ t.C*ρ^t.m
  long : ρ^2 ≤ t.C*w.L
  regular : w.ε ≤ t.C
  core : w.A = w.a^t.p/w.L^2

theorem amp_le (h : t.At w ρ) : w.A ≤ t.amplitude*ρ^t.m*w.L := by
  have hc := t.cpos
  have hl := w.Lpos
  have hr := h.pos
  have hpow : (ρ^t.m)^t.p ≤ ρ^t.m*(ρ^2)^3 := by
    rw [← rpow_mul hr.le, ← pow_mul, ← rpow_natCast ρ, ← rpow_add hr]
    apply rpow_le_rpow_of_exponent_ge hr h.small
    norm_num
    linarith [t.large]
  rw [h.core,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (t.C*ρ^t.m)^t.p := rpow_le_rpow w.pos.le h.upper (zero_le_one.trans t.power.le)
    _ = t.C^t.p*(ρ^t.m)^t.p := mul_rpow hc.le (by positivity)
    _ ≤ t.C^t.p*(ρ^t.m*(ρ^2)^3) := by gcongr
    _ ≤ t.C^t.p*(ρ^t.m*(t.C*w.L)^3) := by gcongr; exact h.long
    _ = _ := by unfold amplitude; ring

theorem amp_small (h : t.At w ρ) : w.A ≤ t.amplitude*ρ^t.m :=
  (t.amp_le h).trans (mul_le_of_le_one_right
    (mul_nonneg t.amp_pos.le (rpow_pos_of_pos h.pos _).le) w.small)

theorem log_estimate (h : t.At w ρ) : (1+|log w.a|)*ρ^t.slack ≤ t.logCoeff := by
  have hc := t.cpos
  have hr := h.pos
  have hd := t.slack_pos
  have hm := t.mpos
  have hc' := log_nonneg t.unit
  have h1 := log_le_log (rpow_pos_of_pos hr _) h.lower
  rw [log_mul hc.ne' w.pos.ne',log_rpow hr] at h1
  have h2 : |log w.a| ≤ log t.C + (t.m+1/2)*(-log ρ) := by
    rw [abs_of_nonpos (log_nonpos w.pos.le w.small_a)]
    linarith
  have k : -log ρ * ρ^t.slack ≤ 1/t.slack := by
    have h3 := log_le_sub_one_of_pos (rpow_pos_of_pos hr (-t.slack))
    rw [log_rpow hr, rpow_neg hr.le] at h3
    have hp := rpow_pos_of_pos hr t.slack
    rw [le_div_iff₀ hd]
    have h4 := mul_le_mul_of_nonneg_right h3 hp.le
    rw [sub_mul, inv_mul_cancel₀ hp.ne'] at h4
    linarith
  unfold logCoeff
  calc
    _ ≤ (1 + (log t.C + (t.m+1/2)*(-log ρ)))*ρ^t.slack := by gcongr
    _ = (1+log t.C)*ρ^t.slack + (t.m+1/2)*(-log ρ * ρ^t.slack) := by ring
    _ ≤ (1+log t.C)*1 + (t.m+1/2)*(1/t.slack) := by
      have := rpow_le_one hr.le h.small hd.le
      gcongr
    _ = _ := by ring

end Terminal
end Ricci5.Kummer.Projection
