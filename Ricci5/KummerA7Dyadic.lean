import Ricci5.KummerA7Scalar

/-! # Both dyadic families and their strict summability thresholds -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A7

abbrev Shell := ℕ × ℕ
abbrev Index := Unit ⊕ Shell ⊕ Shell

def height (D ν : ℝ) (i : Shell) : ℝ :=
  D * (2:ℝ)^(4*(i.1:ℝ)-2*ν*(i.2:ℝ))

def supportBound (D β : ℝ) (i : Shell) : ℝ :=
  D * (2:ℝ)^(-β*(i.1:ℝ)+4*(i.2:ℝ))

def size (D ν : ℝ) : Index → ℝ :=
  Sum.elim (fun _ => D) (Sum.elim (height D ν) (height D ν))

def vol (D V m : ℝ) : Index → ℝ :=
  Sum.elim (fun _ => V) (Sum.elim (supportBound D (2*m+1/2)) (supportBound D (4*m+1)))

variable {A V D β ν : ℝ}

theorem supported_price (a : 0 ≤ A) (v : 0 ≤ V) :
    price A (A*V) = A * V ^ (2/5 : ℝ) := by
  rw [price,Real.mul_rpow a v,←mul_assoc,←Real.rpow_add_of_nonneg a (by norm_num) (by norm_num),
    show (3/5:ℝ) + 2/5 = 1 by norm_num,Real.rpow_one]

theorem cost_formula (d : 0 ≤ D) (i : Shell) :
    price (height D ν i) (height D ν i * supportBound D β i) =
      (D*D^(2/5 : ℝ))*(((2:ℝ)^(4-β*2/5))^i.1*((2:ℝ)^(-(2*ν-8/5)))^i.2) := by
  unfold height supportBound
  rw [supported_price (by positivity) (by positivity),
    Real.mul_rpow d (by positivity),←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) _ i.1,
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) _ i.2,
    mul_mul_mul_comm D _ (D ^ (2/5:ℝ)),←Real.rpow_add (by norm_num : (0:ℝ)<2),
    ←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  congr 2
  ring

theorem price_series (d : 0 ≤ D) (b : 10 < β) (v : 4/5 < ν) :
    Summable (fun i => price (height D ν i) (height D ν i * supportBound D β i)) := by
  simp_rw [cost_formula d]
  apply Summable.mul_left
  have aux (z : ℝ) (p : z < 0) := summable_geometric_of_lt_one (Real.rpow_nonneg
    (by norm_num : (0:ℝ) ≤ 2) z) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) p)
  exact (aux _ (by linarith)).mul_of_nonneg (aux _ (by linarith))
    (fun i => by dsimp; positivity) (fun i => by dsimp; positivity)

theorem size_nn (d : 0 ≤ D) (ν : ℝ) : ∀ i, 0 ≤ size D ν i := by
  rintro (_|i|i) <;> simp only [size,Sum.elim_inl,Sum.elim_inr,height] <;> positivity

theorem vol_nn (d : 0 ≤ D) (a : 0 ≤ V) (m : ℝ) : ∀ i, 0 ≤ vol D V m i := by
  rintro (_|i|i) <;> simp only [vol,Sum.elim_inl,Sum.elim_inr,supportBound] <;> positivity

theorem dyadic_series (d : 0 ≤ D) (V : ℝ) {m : ℕ} (h : 5 ≤ m) (v : 4/5 < ν) :
    Summable (fun i => price (size D ν i) (size D ν i * vol D V m i)) := by
  have p : 5 ≤ (m:ℝ) := by exact_mod_cast h
  apply Summable.sum
  · exact (hasSum_fintype _).summable
  apply Summable.sum
  · exact price_series (β:=2*(m:ℝ)+1/2) d (by linarith) v
  · exact price_series (β:=4*(m:ℝ)+1) d (by linarith) v

end Ricci5.A7
