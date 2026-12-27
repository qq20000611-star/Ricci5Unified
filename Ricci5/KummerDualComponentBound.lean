import Ricci5.KummerPhysicalOriginalData

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Control of all four components by the dual length and the diagonal
of the varying metric. No lower bound on the smallest eigenvalue is
needed for this direction of the comparison. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder.SecondOrder.Frame
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

theorem coordinate_size {G : Mat} (h : G.PosDef) (b : R) (j : Fin 4) :
    2 * |b j| ≤ G j j + (Dilation.dualLength G b)^2 := by
  have sq : b ⬝ᵥ (G⁻¹ *ᵥ b) ≤ (Dilation.dualLength G b)^2 := by
    unfold Dilation.dualLength
    rcases le_total 0 (b ⬝ᵥ (G⁻¹ *ᵥ b)) with hu|hu
    · exact (Real.sq_sqrt hu).ge
    · exact hu.trans (sq_nonneg _)
  have a := (EHMaximum.RealChart.dual_test h b (Pi.single j 1)).trans sq
  have c := (EHMaximum.RealChart.dual_test h b (-(Pi.single j 1 : R))).trans sq
  have e : (Pi.single j (1:ℝ) : R) ⬝ᵥ (G *ᵥ (Pi.single j 1)) = G j j := by
    simp
  rw [Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,dotProduct_neg,neg_neg,e] at c
  rw [e] at a
  simp only [dotProduct_single,mul_one] at a c
  rcases le_total 0 (b j) with hj | hj
  · rw [abs_of_nonneg hj]; linarith
  · rw [abs_of_nonpos hj]; linarith

theorem along_control {m : ℕ → Mat} {A : Mat} {b : ℕ → R} {w : ℕ → ℝ} {z : ℝ}
    (diag : ∀ i, Tendsto (fun n => m n i i) atTop (𝓝 (A i i)))
    (lim : Tendsto w atTop (𝓝 z)) (hz : 0<z)
    (le : ∀ᶠ n in atTop, w n * Dilation.dualLength (m n) (b n) ≤ 1) :
    ∃ U : ℝ, ∀ᶠ n in atTop, (m n).PosDef → ∀ j, |b n j|≤U := by
  let B : ℝ := ∑ j, |A j j|
  have small : ∀ᶠ n in atTop, ∀ j, m n j j < B+1 := by
    apply eventually_all.mpr
    intro j
    have e : |A j j|≤B := Finset.single_le_sum (fun i _ => abs_nonneg (A i i)) (Finset.mem_univ j)
    exact (diag j).eventually_lt_const (by linarith [le_abs_self (A j j)])
  refine ⟨(B+1+(1/(z/2))^2)/2,?_⟩
  filter_upwards [small,lim.eventually_const_lt (half_lt_self hz),le] with n hn hw hlen hpos j
  have l : Dilation.dualLength (m n) (b n) ≤ 1/(z/2) := by
    rw [le_div_iff₀' (half_pos hz)]
    exact (mul_le_mul_of_nonneg_right hw.le (Real.sqrt_nonneg _)).trans hlen
  have v := (coordinate_size hpos (b n) j).trans (add_le_add (hn j).le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) l 2))
  linarith

end Physical
end Ricci5.Kummer.Concentration
