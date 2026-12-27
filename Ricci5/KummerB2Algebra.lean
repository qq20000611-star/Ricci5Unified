import Ricci5.KummerB2Good

/-! # Products and linear combinations in a relative chart -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {U : Region Ω m} {f g h : Field Ω m ι}
  {F G : Fin m → Field Ω m ι}

namespace Basic

theorem add (a : Basic U R f) (b : Basic U R g) : Basic U R (f+g) := by
  refine ⟨Uniform.add a.values b.values,(Uniform.add a.lipschitz b.lipschitz).congr ?_⟩
  intro t x _
  simp only [slope,after,before,Pi.add_apply]
  ring

theorem mul (a : Basic U R f) (b : Basic U R g) : Basic U R (f*g) := by
  refine ⟨Uniform.mul a.values b.values,((Uniform.mul a.lipschitz b.values.after).add
    (a.values.before.mul b.lipschitz)).congr ?_⟩
  intro t x _
  simp only [slope,before,after,Pi.mul_apply]
  ring

end Basic

namespace Second
theorem add (a : Second U R f F) (b : Second U R g G) :
    Second U R (f+g) (fun i => F i + G i) := by
  refine (Uniform.add a b).congr ?_
  intro t x _
  simp only [rem,tangent,before,after,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

theorem mul (a : Second U R f F) (b : Second U R g G)
    (u : Basic U R f) (v : Basic U R g) :
    Second U R (f*g) (fun i => (F i)*g + f*(G i)) := by
  refine (((Uniform.mul a v.values.before).add (u.values.before.mul b)).add
    (Uniform.mul u.lipschitz v.lipschitz)).congr ?_
  intro t x _
  have h : tangent U (fun i => F i * g + f * G i) t x =
      tangent U F t x * before U g t x + before U f t x * tangent U G t x := by
    simp only [tangent,before,Pi.mul_apply,Pi.add_apply,mul_add,Finset.sum_add_distrib,
      Finset.sum_mul,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  simp only [rem,slope,h,before,after,Pi.mul_apply]
  ring
end Second

namespace Good

theorem add (a : Good U R n f) (b : Good U R n g) : Good U R n (f+g) := by
  induction n generalizing f g with
  | zero => exact a.basic.add b.basic
  | succ n ih =>
    exact step (a.basic.add b.basic) (a.second.add b.second)
      (fun i => ih (a.derivative i) (b.derivative i))

theorem mul (a : Good U R n f) (b : Good U R n g) : Good U R n (f*g) := by
  induction n generalizing f g with
  | zero => exact a.basic.mul b.basic
  | succ n ih =>
    exact step (a.basic.mul b.basic) (a.second.mul b.second a.basic b.basic)
      (fun i => (ih (a.derivative i) b.down).add (ih a.down (b.derivative i)))

theorem fixed {a : Ω → ι → ℝ} {C : ℝ} (c : 0 ≤ C) (k : ∀ w j, |a w j| ≤ C) :
    Good U R n (fun w _ j _ => a w j) := by
  have van : Uniform R (fun _ : U.Edge × ι => fun _ => (0:ℝ)) := Uniform.scalar _ _
  have b : Basic U R (fun w _ j _ => a w j) :=
    ⟨Uniform.const (a := fun t : U.Pt × ι => a t.1.w t.2) c (fun t => k _ _),
      van.congr (by intro t x _; simp [slope,after,before])⟩
  induction n generalizing a C with
  | zero => exact b
  | succ n ih =>
    apply step b (F:=fun _ => fun _ _ _ _ => 0)
    · exact van.congr (by intro t x _; simp [rem,tangent,before,after])
    · intro i
      exact ih (a:=fun _ _ => 0) (C:=0) le_rfl (by simp)
        ⟨Uniform.scalar _ _,van.congr (by intro t x _; simp [slope,before,after])⟩

theorem scalar (U : Region Ω m) (R : ℝ) (n : ℕ) (t : ℝ) :
    Good U R n (fun _ _ (_ : ι) _ => t) := fixed (abs_nonneg t) fun _ _ => le_rfl

theorem neg (a : Good U R n f) : Good U R n (-f) :=
  ((scalar U R n (-1)).mul a).congr (by intro t x _; simp [sample])

theorem sub (a : Good U R n f) (b : Good U R n g) : Good U R n (f-g) := by
  rw [sub_eq_add_neg]; exact a.add b.neg

theorem sum {I : Type*} [Fintype I] {z : I → Field Ω m ι}
    (a : ∀ i, Good U R n (z i)) : Good U R n (fun w p j x => ∑ i, z i w p j x) := by
  classical
  suffices ∀ s : Finset I, Good U R n (fun w p j x => ∑ i ∈ s, z i w p j x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact scalar _ _ _ 0
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (a i).add ih

end Good
end Ricci5.Kummer.AxialGauge
