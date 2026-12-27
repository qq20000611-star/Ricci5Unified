import Ricci5.KummerB2Order

/-! # Uniform estimates at every fixed transverse order -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω Λ : Type*} {R r α : ℝ} {f g : Ω → X → ℝ} {n m : ℕ}

namespace Uniform
theorem smooth (h : Uniform R f) : Smooth R f := (h 0).smooth
theorem val (h : Uniform R f) : Val R f := (h 0).basic.value
theorem derivative (h : Uniform R f) (i) : Uniform R (part f i) :=
  fun n => (h (n+1)).derivative i
theorem congr (h : Uniform R f) (e : Agree R f g) : Uniform R g := fun n => (h n).congr e
theorem comp (h : Uniform R f) (φ : Λ → Ω) : Uniform R (fun i => f (φ i)) :=
  fun n => (h n).comp φ
theorem add (h : Uniform R f) (k : Uniform R g) : Uniform R (fun w x => f w x + g w x) :=
  fun n => (h n).add (k n)
theorem sub (h : Uniform R f) (k : Uniform R g) : Uniform R (fun w x => f w x - g w x) :=
  fun n => (h n).sub (k n)
theorem mul (h : Uniform R f) (k : Uniform R g) : Uniform R (fun w x => f w x * g w x) :=
  fun n => (h n).mul (k n)
theorem const {a : Ω → ℝ} {C : ℝ} (c : 0 ≤ C) (h : ∀ w, |a w| ≤ C) :
    Uniform R (fun w _ => a w) := fun _ => Order.const c h
theorem scalar (R : ℝ) (c : ℝ) : Uniform R (fun _ : Ω => fun _ => c) :=
  fun _ => Order.scalar _ _ _
theorem scale (h : Uniform R f) (c : ℝ) : Uniform R (fun w x => c*f w x) :=
  (scalar R c).mul h
theorem div (h : Uniform R f) (c : ℝ) : Uniform R (fun w x => f w x/c) := by
  simp only [div_eq_mul_inv]; exact h.mul (scalar _ _)
theorem neg (h : Uniform R f) : Uniform R (fun w x => -f w x) := by
  simpa only [neg_one_mul] using h.scale (-1)
theorem sum {ι : Type*} [Fintype ι] {F : Ω → X → ι → ℝ}
    (h : ∀ i, Uniform R (fun w x => F w x i)) : Uniform R (fun w x => ∑ i, F w x i) :=
  fun n => Order.sum (fun i => h i n)

theorem jets (h : Uniform R f) (l) : Uniform R (jet f l) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.derivative i

theorem holder (h : Uniform R f) (a : 0 < α) (d : α ≤ 1) : Bounded R α f :=
  h.val.holder h.smooth (fun i => (h.derivative i).val) a d

theorem of_val (s : Smooth R f) (h : ∀ l, Val R (jet f l)) : Uniform R f := by
  refine fun _ => ⟨s,fun l _ => (h l).holder (s.jet l) (fun i => h (i::l)) ?_ ?_⟩ <;>
    norm_num [half]

end Uniform

theorem Order.jets (h : Order R (n+m) f) (l : List IX) (k : l.length ≤ m) :
    Order R n (jet f l) := by
  refine ⟨h.smooth.jet l,fun q a => ?_⟩
  have e : jet (jet f l) q = jet f (q++l) := by
    funext w
    exact (diff_append _ _).symm
  rw [e]
  exact h.bound _ (List.length_append .. ▸ Nat.add_le_add a k)

structure ChartMetric (R : ℝ) (g : Ω → X → Mx) : Prop where
  positive : ∀ w x, x ∈ ball (0:X) R → (g w x).PosDef
  entries : ∀ i j, Uniform R (fun w x => g w x i j)
  inverse : ∀ i j, Uniform R (fun w x => (g w x)⁻¹ i j)

namespace ChartMetric
variable {G : Ω → X → Mx} (h : ChartMetric R G)

include h
theorem regular (w) {x} (hx : x ∈ ball (0:X) R) : RegularAt (G w) x :=
  ⟨Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) (h.positive w),
    fun i j => ((h.entries i j).smooth w x hx).of_le (by simp)⟩

theorem gamma (l i j) : Uniform R (fun w x => christoffel (G w) x l i j) :=
  Uniform.scale (Uniform.sum (fun k => (h.inverse l k).mul
    ((((h.entries j k).derivative i).add ((h.entries i k).derivative j)).sub
      ((h.entries i j).derivative k)))) _

theorem comp (φ : Λ → Ω) : ChartMetric R (fun w => G (φ w)) :=
  ⟨fun w => h.positive (φ w),fun i j => (h.entries i j).comp φ,
    fun i j => (h.inverse i j).comp φ⟩

end ChartMetric
end Ricci5.Kummer.AxialGauge
