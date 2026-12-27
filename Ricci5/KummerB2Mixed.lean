import Ricci5.KummerB2Product

/-! # Uniform mixed regularity agrees with joint smoothness and jet bounds -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {U : Region Ω m} {f g : Field Ω m ι}
  {F G : Fin m → Field Ω m ι}

namespace Mixed

theorem values (a : Mixed U R f) : Spatial U R f := (a 0).values
theorem derivative (a : Mixed U R f) (i) : Mixed U R (da f i) :=
  fun n => (a (n+1)).derivative i
theorem part (a : Mixed U R f) (i) : Mixed U R (dx f i) := fun n => (a n).part i
theorem jets (a : Mixed U R f) (l) : Mixed U R (spatial f l) := fun n => (a n).jets l
theorem parameters (a : Mixed U R f) (l) : Mixed U R (param f l) := by
  induction l with
  | nil => exact a
  | cons i l ih => exact ih.derivative i

theorem joint (a : Mixed U R f) : Joint U R f := by
  intro w j z hz
  have op := (U.opens w).prod (isOpen_ball (x:=(0:X)) (ε:=R))
  apply ContDiffOn.contDiffAt _ (op.mem_nhds hz)
  rw [contDiffOn_infty]
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun t ht => ((a 1).joint_deriv w j t ht).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen op]
    refine ⟨fun t ht => ((a 1).joint_deriv w j t ht).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    apply op.contDiffOn_iff.mpr
    intro t ht
    have ep := lin_contDiff (u:=fun i (s : Param m × X) => da f i w s.1 j s.2)
      (fun i => (ih (a.derivative i)).contDiffAt (op.mem_nhds ht))
    have ex := lin_contDiff (u:=fun i (s : Param m × X) => dx f i w s.1 j s.2)
      (fun i => (ih (a.part i)).contDiffAt (op.mem_nhds ht))
    refine ContDiffAt.congr_of_eventuallyEq
      ((ep.clm_comp (contDiffAt_const (c:=ContinuousLinearMap.fst ℝ (Param m) X))).add
        (ex.clm_comp (contDiffAt_const (c:=ContinuousLinearMap.snd ℝ (Param m) X)))) ?_
    exact eventually_of_mem (op.mem_nhds ht) fun y hy => ((a 1).joint_deriv w j y hy).fderiv

theorem raw (a : Mixed U R f) : Raw U R f := ⟨a.joint,fun l => (a.parameters l).values⟩
theorem congr (a : Mixed U R f) (e : OnRegion U R f g) : Mixed U R g :=
  fun n => (a n).congr e
theorem add (a : Mixed U R f) (b : Mixed U R g) :
    Mixed U R (fun w p j x => f w p j x + g w p j x) := fun n => (a n).add (b n)
theorem mul (a : Mixed U R f) (b : Mixed U R g) :
    Mixed U R (fun w p j x => f w p j x * g w p j x) := fun n => (a n).mul (b n)
theorem sub (a : Mixed U R f) (b : Mixed U R g) :
    Mixed U R (fun w p j x => f w p j x - g w p j x) := fun n => (a n).sub (b n)
theorem neg (a : Mixed U R f) : Mixed U R (fun w p j x => -f w p j x) := fun n => (a n).neg
theorem scalar (U : Region Ω m) (R : ℝ) (c : ℝ) :
    Mixed U R (fun _ _ (_ : ι) _ => c) := fun _ => Good.scalar _ _ _ _
theorem scale (a : Mixed U R f) (c : ℝ) : Mixed U R (fun w p j x => c*f w p j x) :=
  (scalar U R c).mul a
theorem div (a : Mixed U R f) (c : ℝ) : Mixed U R (fun w p j x => f w p j x/c) := by
  simp only [div_eq_mul_inv]; exact a.mul (scalar U R _)
theorem fixed {a : Ω → ι → ℝ} {C : ℝ} (c : 0 ≤ C) (k : ∀ w j, |a w j| ≤ C) :
    Mixed U R (fun w _ j _ => a w j) := fun _ => Good.fixed c k
theorem sum {I : Type*} [Fintype I] {z : Ω → Param m → ι → X → I → ℝ}
    (a : ∀ i, Mixed U R (fun w p j x => z w p j x i)) :
    Mixed U R (fun w p j x => ∑ i, z w p j x i) :=
  fun n => Good.sum (fun i => a i n)
theorem holder (a : Mixed U R f) (l : List (Fin m)) (b : List IX)
    {α : ℝ} (p : 0 < α) (q : α ≤ 1) :
    Bounded R α (sample U (spatial (param f l) b)) :=
  Uniform.holder ((a.parameters l).jets b).values p q

end Mixed

theorem mixed_iff : Mixed U R f ↔ Raw U R f := ⟨Mixed.raw,Raw.mixed⟩
end Ricci5.Kummer.AxialGauge
