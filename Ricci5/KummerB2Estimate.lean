import Ricci5.KummerB2Rate

/-! # Uniform transverse estimates with a scale at each observation -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {I : Type*} {R : ℝ} {r s : I → ℝ} {f g : I → X → ℝ}

def Estimate (R : ℝ) (r : I → ℝ) (f : I → X → ℝ) :=
  Uniform R (fun i x => f i x / r i)

namespace Estimate
variable (d : Estimate R r f)
include d

theorem congr (e : Agree R f g) : Estimate R r g :=
  Uniform.congr d (fun i x hx => congrArg (· / r i) (e i x hx))

theorem cast (e : ∀ i, r i = s i) : Estimate R s f := (funext e : r=s) ▸ d

theorem add (b : Estimate R r g) : Estimate R r (fun i x => f i x + g i x) := by
  unfold Estimate
  simp only [add_div]
  exact Uniform.add d b

theorem sub (b : Estimate R r g) : Estimate R r (fun i x => f i x - g i x) := by
  unfold Estimate
  simp only [sub_div]
  exact Uniform.sub d b

theorem mul (b : Estimate R s g) :
    Estimate R (fun i => r i * s i) (fun i x => f i x * g i x) := by
  unfold Estimate
  simpa only [div_mul_div_comm] using Uniform.mul d b

theorem right (b : Uniform R g) : Estimate R r (fun i x => f i x * g i x) := by
  unfold Estimate
  simpa only [div_mul_eq_mul_div] using Uniform.mul d b

theorem left (b : Uniform R g) : Estimate R r (fun i x => g i x * f i x) := by
  unfold Estimate
  simpa only [← mul_div_assoc] using Uniform.mul b d

theorem scale (t : ℝ) : Estimate R r (fun i x => t * f i x) :=
  d.left (Uniform.scalar _ _)

theorem times (b : I → ℝ) (h : ∀ i, 0 < b i) :
    Estimate R (fun i => b i * r i) (fun i x => b i * f i x) :=
  Uniform.congr d (fun i _ _ => (mul_div_mul_left _ _ (h i).ne').symm)

theorem larger (h : ∀ i, 0 < r i) (k : ∀ i, 0 < s i)
    {C : ℝ} (c : 0 ≤ C) (e : ∀ i, r i ≤ C*s i) : Estimate R s f := by
  have u : Uniform R (fun i _ => r i / s i) := Uniform.const c fun i => by
    rw [abs_of_pos (div_pos (h i) (k i)),div_le_iff₀ (k i)]
    exact e i
  refine (Uniform.mul d u).congr ?_
  intro i x _
  dsimp only
  rw [← mul_div_assoc,div_mul_cancel₀ _ (h i).ne']

theorem bounded {C : ℝ} (h : ∀ i, 0 < r i) (c : 0 ≤ C) (e : ∀ i, r i ≤ C) :
    Uniform R f := by
  have a : Uniform R (fun i _ => r i) := Uniform.const c fun i =>
    (abs_of_pos (h i)).trans_le (e i)
  exact (Uniform.mul d a).congr fun i x _ => div_mul_cancel₀ _ (h i).ne'

theorem derivative (j) : Estimate R r (part f j) :=
  (Uniform.derivative d j).congr fun i x _ => partial_div (f i) (r i) j x

theorem jets (l) : Estimate R r (jet f l) := by
  induction l with
  | nil => exact d
  | cons i l ih => exact ih.derivative i

theorem holder (l) {α : ℝ} (a : 0 < α) (b : α ≤ 1) :
    Bounded R α (fun i x => diff l (f i) x / r i) := Uniform.holder (d.jets l) a b

omit d in
theorem sum {ι : Type*} [Fintype ι] {F : I → X → ι → ℝ}
    (h : ∀ l, Estimate R r (fun i x => F i x l)) :
    Estimate R r (fun i x => ∑ l, F i x l) := by
  unfold Estimate
  simp only [Finset.sum_div]
  exact Uniform.sum h

omit d in
theorem const {b : I → ℝ} {C : ℝ} (c : 0 ≤ C) (e : ∀ i, |b i| ≤ C*r i)
    (a : ∀ i, 0 < r i) : Estimate R r (fun i _ => b i) := by
  exact Uniform.const c fun i => by
    rw [abs_div,abs_of_pos (a i),div_le_iff₀ (a i)]
    exact e i
end Estimate
end Ricci5.Kummer.AxialGauge
