import Ricci5.KummerA3LogScale

/-! # The separate spatial and temporal derivatives imply the segment hypotheses -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
namespace LogScale
variable {f ℓ : ℝ → ℝ} {C b q : ℝ}

def segment (x v : ℝ × ℝ) (t : ℝ) := x + t • v

theorem segment_deriv (x v : ℝ × ℝ) (t : ℝ) : HasDerivAt (segment x v) v t := by
  simpa only [segment,one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add x

/-- The stated first spatial and first time bounds in a lifted axial chart. -/
def Derivatives (L F : ℝ × ℝ → ℝ) (C : ℝ) (x : ℝ × ℝ) : Prop :=
  ∃ d : (ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (Real.log ∘ F) d x ∧
    |d (1,0)| ≤ C / L x ∧ |d (0,1)| ≤ C / L x ^ 2

theorem direction {L F : ℝ × ℝ → ℝ} {x v : ℝ × ℝ} {D : ℝ}
    (hz : |v.1| ≤ D*b) (ht : |v.2| ≤ D*b^2)
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, 0 < F (segment x v t))
    (hcon : ContinuousOn (F ∘ segment x v) (Icc 0 1))
    (der : ∀ t ∈ Ioo (0:ℝ) 1, Derivatives L F C (segment x v t)) :
    Path (L ∘ segment x v) (F ∘ segment x v) (C*D) b := by
  refine ⟨hpos,hcon,fun t ht' => ?_⟩
  obtain ⟨d,hd,h₁,h₂⟩ := der t ht'
  refine ⟨d v,hd.comp_hasDerivAt _ (segment_deriv x v t),?_⟩
  have eq : d v = v.1*d (1,0) + v.2*d (0,1) := by
    calc
      d v = d (v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ)) := by simp
      _ = _ := by simp only [map_add,map_smul,smul_eq_mul]
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hz h₁ (abs_nonneg _) ((abs_nonneg _).trans hz))
    (mul_le_mul ht h₂ (abs_nonneg _) ((abs_nonneg _).trans ht))).trans_eq ?_
  simp only [Function.comp_apply,rate,div_pow]
  ring

end LogScale

end Ricci5.Kummer.MovingCap
