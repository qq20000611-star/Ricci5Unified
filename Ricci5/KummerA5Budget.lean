import Ricci5.KummerA5Match

/-! # Uniform high-order bounds with the correct dependence on input size -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {V : Chain} {c ε r : ℝ}

theorem patch_bound (p : Params) (c r : ℝ) {f : Fn} (h : Continuous f) :
    ∃ C, Bdd (patch p c r) f C := by
  let D := p.I ×ˢ Icc (c-r) (c+r)
  have a : IsCompact D := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,d⟩ := a.exists_bound_of_continuousOn h.continuousOn
  refine ⟨C,fun u x => ?_⟩
  obtain ⟨y,z⟩ := abs_le.mp x.space
  rw [←Real.norm_eq_abs]; exact d _ ⟨x.mem,by constructor <;> linarith⟩

theorem SmoothHeat.box_bound (a : SmoothHeat p V) (c r : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ n, Bdd (patch p c r) (V j) C := by
  choose A u using fun j => patch_bound p c r (a.continuous j)
  obtain ⟨C,d,v⟩ := collect_cost (fun i : Fin (n+1) => A i)
  exact ⟨C,d,fun j h => (u j).mono (v ⟨j,by omega⟩)⟩

theorem SmoothHeat.global_bound (a : SmoothHeat p V) (b : ∀ j, periodic p (V j)) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ n, Bdd p.strip (V j) C := by
  have e (j : ℕ) : periodic p (fun x => ‖V j x‖) := by
    intro t h x; exact congrArg (fun r : ℝ => ‖r‖) (b j t h x)
  choose y _ u using fun j => (e j).maximum (a.continuous j).norm.continuousOn
  obtain ⟨C,d,v⟩ := collect_cost (fun i : Fin (n+1) => ‖V i (y i)‖)
  refine ⟨C,d,fun j h x l => ?_⟩
  rw [←Real.norm_eq_abs]; exact (u j x l).trans (v ⟨j,by omega⟩)

theorem combination_cost {ι : Type} [Fintype ι] {H : ι → Chain} (a : ∀ i, SmoothHeat p (H i))
    (c : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ v, High p c (combine H v) (C * ‖v‖) := by
  choose A d u using fun i => (a i).box_bound c p.base (p.k+2)
  have f : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => (d i).le
  refine ⟨1+∑ i, A i,by positivity,fun v j _ l x m => ?_⟩
  rw [combine_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg v)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,mul_comm]
  exact mul_le_mul (u i j l x m) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i)
    (abs_nonneg _) (d i).le

theorem match_cost {ι : Type} [Fintype ι] {H : ι → Chain} {v : Fn → ι → ℝ}
    (a : ∀ i, SmoothHeat p (H i))
    (h : ∀ f, Cancels p c f (combine H (v f)))
    (d : ∃ A : ℝ, 0 < A ∧ ∀ {f M}, Input₁ p c ε f M → ‖v f‖ ≤ A*M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f M}, Input₁ p c ε f M →
      Matched p c ε f (combine H (v f)) (C*M) := by
  obtain ⟨A,k,u⟩ := d
  obtain ⟨B,m,r⟩ := combination_cost a c
  have n : 1 ≤ 1+B*A := le_add_of_nonneg_right (by positivity)
  refine ⟨_,n,?_⟩
  intro f M g
  have f₁ : M ≤ (1+B*A)*M := le_mul_of_one_le_left g.nn n
  refine ⟨g.mono f₁,(SmoothHeat.sum a _).toCaloric,h _,fun j x y => (r _ j x y).mono ?_⟩
  apply (mul_le_mul_of_nonneg_left (u g) m.le).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) g.nn

theorem expansion_cost (p : Params) (c ε : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f M}, Input₁ p c ε f M →
      Matched p c ε f (expansion p c (-moments p c f)) (C*M) := by
  apply match_cost (v:=fun f => -moments p c f) (Qchain_smooth _ _) (expansion_cancel _ _)
  simpa using moment_cost p c ε

theorem tuning_cost (p : Params) (b : Pattern) (ε : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f M}, Input₁ p b.center ε f M →
      Matched p b.center ε f (homogeneous p b f) (C*M) :=
  match_cost (v:=adjustment p b) (fun _ => tone_smooth _ _ _) (homogeneous_cancel _ _)
    (adjustment_cost p b ε)

end Ricci5.Kummer.Terminal
