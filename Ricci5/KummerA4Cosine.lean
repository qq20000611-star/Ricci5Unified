import Ricci5.KummerA4Annuli

/-! # The two signed lifts and the exterior cosine gap -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

def q (z x : ℝ) := Real.cos x - Real.cos z
def arc := Icc (-Real.pi) Real.pi
def away (z r : ℝ) := arc ∩ {x | r ≤ |x-z| ∧ r ≤ |x-(-z)|}

theorem q_period (z : ℝ) : Function.Periodic (q z) (2*Real.pi) :=
  fun y => by simp [q]
theorem q_even (z x : ℝ) : q z (-x) = q z x := by simp [q]

theorem q_lip (z x y : ℝ) : |q z x-q z y| ≤ |x-y| := by
  rw [q,q,sub_sub_sub_cancel_right]
  simpa only [one_mul] using AxisHeat.real_segment (u:=y) (v:=x) (C:=1)
    Real.hasDerivAt_cos (fun t _ => by simpa using Real.abs_sin_le_one t)

theorem q_le (a : (Pattern.pair z hz).atEvent c) (x : ℝ) : |q z x| ≤ |x-c| := by
  simpa only [show q z c = 0 by rw [q,a.pair_cos,sub_self],sub_zero] using q_lip z x c

theorem q_bound (z x : ℝ) : |q z x| ≤ 2 := by
  have h := abs_sub (Real.cos x) (Real.cos z)
  unfold q
  linarith [Real.abs_cos_le_one x,Real.abs_cos_le_one z]

theorem q_zero (hz : z ∈ Ioo 0 Real.pi) (h : x ∈ arc) :
    q z x = 0 ↔ (Pattern.pair z hz).atEvent x := by
  refine ⟨fun i => ?_,fun a => sub_eq_zero.mpr a.pair_cos⟩
  have t := Real.strictAntiOn_cos.injOn
    (show |x| ∈ Icc 0 Real.pi from ⟨abs_nonneg _,abs_le.mpr h⟩)
    (show z ∈ Icc 0 Real.pi from ⟨hz.1.le,hz.2.le⟩)
    ((Real.cos_abs x).trans (sub_eq_zero.mp i))
  exact (abs_eq hz.1.le).mp t

theorem q_gap (hz : z ∈ Ioo 0 Real.pi) (d : 0 < r) :
    ∃ l : ℝ, 0 < l ∧ ∀ x ∈ away z r, l ≤ |q z x| := by
  have h : IsCompact (away z r) := isCompact_Icc.inter_right
    ((isClosed_le continuous_const (by fun_prop : Continuous fun x => |x-z|)).inter
      (isClosed_le continuous_const (by fun_prop : Continuous fun x => |x-(-z)|)))
  by_cases i : (away z r).Nonempty
  · obtain ⟨x,v,b⟩ := h.exists_isMinOn i
      (show Continuous (fun x => |q z x|) by unfold q; fun_prop).continuousOn
    refine ⟨|q z x|,abs_pos.mpr fun e => ?_,fun _ h => b h⟩
    rcases (q_zero hz v.1).mp e with a|a
    · change x = z at a
      exact d.not_ge (by simpa only [a,sub_self,abs_zero] using v.2.1)
    change x = -z at a
    exact d.not_ge (by simpa only [a,sub_self,abs_zero] using v.2.2)
  exact ⟨1,zero_lt_one,fun x a => (i ⟨x,a⟩).elim⟩

theorem dichotomy (hz : z ∈ Ioo 0 Real.pi) (r : ℝ) (a : x ∈ arc) :
    (∃ c, (Pattern.pair z hz).atEvent c ∧ |x-c| ≤ r) ∨ x ∈ away z r := by
  by_cases v : |x-z| ≤ r
  · exact .inl ⟨z,.inl rfl,v⟩
  by_cases i : |x-(-z)| ≤ r
  · exact .inl ⟨-z,.inr rfl,i⟩
  exact .inr ⟨a,(not_le.mp v).le,(not_le.mp i).le⟩

end Mirror

end Ricci5.Kummer.Terminal
