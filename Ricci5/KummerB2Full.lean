import Ricci5.KummerB2Quantity

/-! # Evaluation at chart centres and extension as spatial constants -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {U : Region Ω m} {f g : Quantity Ω m ι}

theorem Mixed.center {b : Field Ω m ι} (a : Mixed U R b) (r : 0 < R) :
    Full U (fun w p j => b w p j 0) := by
  intro n
  refine ⟨fun _ _ hp j => a.joint.smooth_p hp (mem_ball_self r) j,?_⟩
  intro l _
  obtain ⟨C,c,e⟩ := Uniform.val (a.parameters l).values _ ⟨half_pos r,half_lt_self r⟩
  exact ⟨C,c,fun w p hp j => e (⟨w,p,hp⟩,j) 0 (mem_closedBall_self (half_pos r).le)⟩

namespace Full

theorem val (a : Full U f) : BoundQ U f := (a 0).val
theorem smooth (a : Full U f) : SmoothQ U f := (a 0).smooth
theorem derivative (a : Full U f) (i) : Full U (qd f i) := fun n => (a (n+1)).derivative i
theorem parameters (a : Full U f) (l) : Full U (qp f l) := by
  induction l with
  | nil => exact a
  | cons i l ih => exact ih.derivative i

theorem of_bounds (a : SmoothQ U f) (e : ∀ l, BoundQ U (qp f l)) : Full U f :=
  fun _ => ⟨a,fun l _ => e l⟩

theorem lift (a : Full U f) (R : ℝ) : Mixed U R (liftQ f) := by
  apply Raw.mixed
  refine ⟨fun w j z hz => (a.smooth w z.1 hz.1 j).comp z contDiffAt_fst,fun l => ?_⟩
  obtain ⟨C,c,k⟩ := (a.parameters l).val
  exact Uniform.const (a:=fun t : U.Pt × ι => qp f l t.1.w t.1.p t.2) c
    (fun t => k _ _ t.1.mem t.2)

theorem congr (a : Full U f) (e : EqualQ U f g) : Full U g := fun n => (a n).congr e
theorem fixed {b : Ω → ι → ℝ} {C : ℝ} (c : 0 ≤ C) (h : ∀ w i, |b w i| ≤ C) :
    Full U (fun w _ i => b w i) :=
  Mixed.center (Mixed.fixed (U:=U) c h) (show (0:ℝ)<1 from zero_lt_one)
theorem scalar (U : Region Ω m) (s : ℝ) :
    Full U (fun _ _ (_ : ι) => s) := fixed (abs_nonneg s) fun _ _ => le_rfl

theorem add (a : Full U f) (b : Full U g) : Full U (fun w p j => f w p j+g w p j) :=
  fun n => (a n).add (b n)
theorem mul (a : Full U f) (b : Full U g) : Full U (fun w p j => f w p j*g w p j) :=
  fun n => (a n).mul (b n)
theorem scale (a : Full U f) (s : ℝ) : Full U (fun w p j => s*f w p j) :=
  (scalar U s).mul a
theorem neg (a : Full U f) : Full U (fun w p j => -f w p j) :=
  (a.scale (-1)).congr (by intro w p _ j; simp)
theorem sub (a : Full U f) (b : Full U g) : Full U (fun w p j => f w p j-g w p j) :=
  a.add b.neg

theorem sum {I : Type*} [Fintype I] {z : Ω → Param m → ι → I → ℝ}
    (a : ∀ i, Full U (fun w p j => z w p j i)) :
    Full U (fun w p j => ∑ i, z w p j i) :=
  Mixed.center (Mixed.sum (z:=fun w p j _ i => z w p j i) fun i =>
    (a i).lift 1) zero_lt_one

theorem prod {I : Type*} [Fintype I] {z : Ω → Param m → ι → I → ℝ}
    (a : ∀ i, Full U (fun w p j => z w p j i)) :
    Full U (fun w p j => ∏ i, z w p j i) := by
  classical
  suffices ∀ s : Finset I, Full U (fun w p j => ∏ i ∈ s, z w p j i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact scalar _ _
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (a i).mul ih

theorem reindex (a : Full U f) (φ : Ω → Λ → ι) :
    Full U (fun w p j => f w p (φ w j)) := by
  refine of_bounds (fun w p hp j => a.smooth w p hp _) (fun l => ?_)
  obtain ⟨C,c,k⟩ := (a.parameters l).val
  exact ⟨C,c,fun w p hp j => k w p hp (φ w j)⟩

end Full
end Ricci5.Kummer.AxialGauge
