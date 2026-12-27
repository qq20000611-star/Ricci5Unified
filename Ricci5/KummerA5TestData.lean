import Ricci5.KummerA5Matrix

/-! # An explicit nonzero forcing in both weighted spaces -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace PowerTest
def lag (p : Params) : Fn := fun v => p.T-v.1
def source (p : Params) : Fn := (lag p)^(p.m+1)

theorem source_eval (p : Params) (v : Point) : source p v = (p.T-v.1)^(p.m+1) := rfl

variable {p : Params} {u : Point} {M r : ℝ} {E : Set Point}

theorem lag_size (d : 0 < r) (l : 1 ≤ M) (s : E ⊆ p.strip)
    (h : ∀ v ∈ E, p.T-v.1 ≤ M*r^2) : Source E (lag p) p.α 2 r (2*M) := by
  have e : 0 ≤ M := zero_le_one.trans l
  have y : Bdd E (lag p) (M*r^(2:ℝ)) := by
    intro v m
    rw [lag,Real.rpow_two,abs_of_nonneg (sub_nonneg.mpr (s m).2)]
    exact h v m
  refine ⟨y.mono (by gcongr; linarith),osc_from_short d e p.holder.pos.le y ?_⟩
  intro v _ w _ t i j k
  have a := exchange_power i d (show 0 ≤ 2*M by positivity) j
    (show p.α ≤ (2:ℝ) by linarith [p.holder.lt]) 2
  rw [sub_self,Real.rpow_zero,mul_one,Real.rpow_two] at a
  rw [lag,lag,sub_sub_sub_cancel_left,abs_sub_comm]
  exact k.time.trans ((le_mul_of_one_le_left (sq_nonneg _) (by linarith : 1 ≤ 2*M)).trans a)

theorem powers (d : 0 < r) (m : 0 ≤ M) (h : Source E (lag p) p.α 2 r M) (n : ℕ) :
    Source E ((lag p)^n) p.α (2*(n:ℝ)) r ((2*M)^n) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,mul_zero]
    refine ⟨fun x _ => by simp,?_⟩
    intro x _ y _ t l _
    simp only [Pi.one_apply,sub_self,abs_zero]
    positivity
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,mul_add,mul_one,mul_comm ((2*M)^n),add_comm (2*(n:ℝ))]
    exact h.mul ih d m (by positivity) |>.congr fun _ _ => by simp [mul_comm]

theorem datum (p : Params) (b : Pattern) : Datum p b (source p) := by
  have v : 0 ≤ p.T-p.t₀ := sub_nonneg.mpr p.span.le
  have y : p.γ ≤ 2*((p.m+1:ℕ):ℝ) := by
    unfold Params.γ Params.w Params.k Params.n; push_cast; linarith [p.gain.lt]
  refine ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,?_,⟨(2*(2*4:ℝ))^(p.m+1),by positivity,?_⟩⟩
  · have e := lag_size (p:=p) zero_lt_one (show 1 ≤ 1+(p.T-p.t₀) by linarith) (Subset.refl _)
      (fun x g => by simp; linarith [g.1])
    exact ⟨_,by positivity,(powers zero_lt_one (by positivity) e (p.m+1)).unit 0⟩
  intro c _ u i
  have e := lag_size i.pos (by norm_num : (1:ℝ) ≤ 4) (E:=window p c u) (p:=p) (fun _ h => h.1)
    (fun _ g => by nlinarith [(i.box g).past])
  exact (powers i.pos (by positivity) e (p.m+1)).lower i.pos i.dup (by positivity) y

def force (p : Params) (b : Pattern) : Y p b := (datum p b).pack
end PowerTest

end Ricci5.Kummer.Terminal
