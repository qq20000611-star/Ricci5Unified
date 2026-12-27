import Ricci5.KummerB2Full

/-! # Spatial and relative derivatives with a prescribed size in each chart -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {U : Region Ω m} {f g : Field Ω m ι}
  {F G : Fin m → Field Ω m ι}
variable {a b : Ω → ι → ℝ}

def Rated (U : Region Ω m) (R : ℝ) (a : Ω → ι → ℝ) (f : Field Ω m ι) :=
  Mixed U R (fun w p i x => f w p i x / a w i)

def AtMost (a b : Ω → ι → ℝ) :=
  ∃ C ≥ 0, ∀ w i, |a w i| ≤ C*|b w i|

theorem partial_div {d : ℕ} (f : Param d → ℝ) (b : ℝ) (j x) :
    D (fun y => f y/b) j x = D f j x/b := by
  have e : (fun y => f y/b) = b⁻¹ • f := by
    funext y
    rw [div_eq_inv_mul]
    rfl
  rw [e,partialDeriv,fderiv_const_smul_field,div_eq_inv_mul]
  rfl

namespace Rated
variable (d : Rated U R a f)

include d
theorem congr (e : OnRegion U R f g) : Rated U R a g := by
  apply Mixed.congr d
  rintro ⟨t,j⟩ x hx
  simp only [sample,e.atPoint t.mem j hx]
theorem add (e : Rated U R a g) : Rated U R a (fun w p i x => f w p i x + g w p i x) := by
  unfold Rated
  simp only [add_div]
  exact Mixed.add d e
theorem sub (e : Rated U R a g) : Rated U R a (fun w p i x => f w p i x - g w p i x) := by
  unfold Rated
  simp only [sub_div]
  exact Mixed.sub d e
theorem neg : Rated U R a (fun w p i x => -f w p i x) := by
  unfold Rated
  simp only [neg_div]
  exact Mixed.neg d
theorem mul (e : Rated U R b g) :
    Rated U R (fun w i => a w i*b w i) (fun w p i x => f w p i x * g w p i x) := by
  unfold Rated
  simpa only [div_mul_div_comm] using Mixed.mul d e
theorem mul_left (e : Mixed U R g) :
    Rated U R a (fun w p i x => g w p i x * f w p i x) := by
  unfold Rated
  simpa only [← mul_div_assoc] using Mixed.mul e d
theorem mul_right (e : Mixed U R g) :
    Rated U R a (fun w p i x => f w p i x * g w p i x) := by
  unfold Rated
  simpa only [div_mul_eq_mul_div] using Mixed.mul d e
theorem scale (c : ℝ) : Rated U R a (fun w p i x => c*f w p i x) :=
  d.mul_left (Mixed.scalar U R c)

theorem change (h : ∀ w i, 0 < a w i) (k : AtMost a b) : Rated U R b f := by
  obtain ⟨C,c,k⟩ := k
  have t : Mixed U R (fun w _ i _ => a w i/b w i) := by
    refine Mixed.fixed c (fun w i => ?_)
    rw [abs_div]
    exact div_le_of_le_mul₀ (abs_nonneg _) c (k w i)
  refine (Mixed.mul d t).congr ?_
  rintro ⟨p,j⟩ x hx
  simp only [sample]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (h _ _).ne']

theorem mixed (h : ∀ w i, 0 < a w i) (k : ∃ C ≥ 0, ∀ w i, a w i ≤ C) :
    Mixed U R f := by
  obtain ⟨C,c,k⟩ := k
  have t : Mixed U R (fun w _ i _ => a w i) := Mixed.fixed c fun w i =>
    (abs_of_pos (h _ _)).trans_le (k _ _)
  refine (Mixed.mul d t).congr ?_
  rintro ⟨p,j⟩ x _
  exact div_mul_cancel₀ _ (h _ _).ne'

theorem part (k) : Rated U R a (dx f k) := by
  refine (Mixed.part d k).congr ?_
  rintro ⟨p,j⟩ x hx
  exact partial_div (f p.w p.p j) _ _ _

theorem derivative (k) : Rated U R a (da f k) := by
  refine (Mixed.derivative d k).congr ?_
  rintro ⟨p,j⟩ x _
  exact partial_div (fun q => f p.w q j x) _ _ _

theorem jets (l) : Rated U R a (spatial f l) := by
  induction l with
  | nil => exact d
  | cons i l ih => exact ih.part i

theorem parameters (l) : Rated U R a (param f l) := by
  induction l with
  | nil => exact d
  | cons i l ih => exact ih.derivative i

theorem center (p : 0 < R) : Full U (fun w q i => f w q i 0 / a w i) :=
  Mixed.center d p
end Rated

theorem Rated.sum {I : Type*} [Fintype I] {z : Ω → Param m → ι → X → I → ℝ}
    (d : ∀ i, Rated U R a (fun w p j x => z w p j x i)) :
    Rated U R a (fun w p j x => ∑ i, z w p j x i) := by
  unfold Rated
  simp only [Finset.sum_div]
  exact Mixed.sum d

end Ricci5.Kummer.AxialGauge
