import Ricci5.CapHeatPrimitives

/-! Bounded functions with constant backward differences and bounded
functions with constant second differences. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.CapHeat
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g k : ℝ → E} {A B T : ℝ}


theorem step_zero (u : ℕ → E) {d : E} (b : ∀ n, ‖u n‖≤B)
    (h : ∀ n, u (n+1)-u n=d) : d=0 := by
  have eq (n : ℕ) : u n-u 0=(n:ℝ) • d := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_smul,one_smul,←ih,←h n]
      abel
  by_contra e
  obtain ⟨n,r⟩ := exists_nat_gt ((B+B)/‖d‖)
  have v := (norm_sub_le (u n) (u 0)).trans (add_le_add (b n) (b 0))
  rw [eq, norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg n)] at v
  exact (not_lt_of_ge v) ((div_lt_iff₀ (norm_pos_iff.mpr e)).mp r)

theorem backward_constant (b : ∀ t≤T, ‖f t‖≤B)
    (h : ∀ r : ℝ, 0≤r → ∀ t≤T, f t-f (t-r)=f T-f (T-r))
    {t : ℝ} (ht : t≤T) : f t=f T := by
  let r := T-t
  have hr : 0≤r := sub_nonneg.mpr ht
  have m (n : ℕ) : T-n*r≤T := sub_le_self _ (by positivity)
  have e : f (T-r)-f T=0 := by
    apply step_zero (fun n => f (T-n*r)) (fun n => b _ (m n))
    intro n
    rw [Nat.cast_succ,show T-((n:ℝ)+1)*r=T-n*r-r by ring]
    have l := congrArg Neg.neg (h r hr _ (m n))
    simpa only [neg_sub] using l
  simpa [r] using sub_eq_zero.mp e

theorem increment_zero (b : ∀ z, ‖f z‖≤B) (h : ℝ)
    (p : ∀ z, f (z+h)-f z=f h-f 0) (z : ℝ) : f (z+h)=f z := by
  apply sub_eq_zero.mp
  rw [p]
  apply step_zero (fun n => f (n*h)) (fun n => b _)
  intro n
  rw [Nat.cast_succ,add_mul,one_mul]
  exact p _

theorem second_constant (b : ∀ z, ‖f z‖≤B)
    (p : ∀ h z, f (z+h+h)-f (z+h)-(f (z+h)-f z)=
      f (h+h)-f h-(f h-f 0)) (z : ℝ) : f z=f 0 := by
  have e (h x : ℝ) : f (x+h+h)-f (x+h)=f (x+h)-f x := by
    apply increment_zero (f:=fun y => f (y+h)-f y)
      (fun y => (norm_sub_le _ _).trans (add_le_add (b (y+h)) (b y))) h _ x
    intro y
    simpa only [zero_add] using p h y
  have j (n : ℕ) : f (n*z+z)-f (n*z)=f z-f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (e z _).trans ih
  apply sub_eq_zero.mp
  apply step_zero (fun n => f (n*z)) (fun n => b _)
  intro n
  rw [Nat.cast_succ,add_mul,one_mul]
  exact j n

end Ricci5.Kummer.CapHeat
