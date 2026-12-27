import Ricci5.KummerA2Derivatives

/-! # Spatial polynomial factors in differentiated Gaussians -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

inductive Poly : (E → ℝ) → Prop
  | const (a : ℝ) : Poly (fun _ => a)
  | form (v : E) : Poly (fun x => ⟪x,v⟫)
  | sq : Poly (fun x => ‖x‖^2)
  | add {p q} : Poly p → Poly q → Poly (fun x => p x + q x)
  | mul {p q} : Poly p → Poly q → Poly (fun x => p x * q x)

namespace Poly
variable {p : E → ℝ} (h : Poly p)
include h

theorem smooth : ContDiff ℝ ∞ p := by
  induction h with
  | const => exact contDiff_const
  | form => exact contDiff_id.inner ℝ contDiff_const
  | sq => exact contDiff_id.norm_sq ℝ
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem derivative (v : E) : ∃ q : E → ℝ, Poly q ∧ ∀ x,
    HasDerivAt (fun s : ℝ => p (x+s•v)) (q x) 0 := by
  have a (x : E) : HasDerivAt (fun s : ℝ => x+s•v) v 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  induction h with
  | const c => exact ⟨_,const 0,fun _ => hasDerivAt_const _ c⟩
  | form u =>
    refine ⟨_,const ⟪v,u⟫,fun x => ?_⟩
    simpa using! (a x).inner ℝ (hasDerivAt_const (0:ℝ) u)
  | sq =>
    refine ⟨_,(const 2).mul (form v),fun x => ?_⟩
    simpa using! (a x).norm_sq
  | add _ _ s t =>
    obtain ⟨_,b,e⟩ := s
    obtain ⟨_,c,d⟩ := t
    exact ⟨_,b.add c,fun x => (e x).add (d x)⟩
  | mul b c s t =>
    obtain ⟨_,f,e⟩ := s
    obtain ⟨_,g,d⟩ := t
    refine ⟨_,(f.mul c).add (b.mul g),fun x => ?_⟩
    simpa only [zero_smul,add_zero] using! (e x).mul (d x)

theorem growth : ∃ n : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∀ z : Y, |p z.2| ≤ M * size z ^ n := by
  induction h with
  | const c =>
    exact ⟨0,max 1 |c|,le_max_left _ _,fun z => by simp⟩
  | form v =>
    refine ⟨1,max 1 ‖v‖,le_max_left _ _,fun z => ?_⟩
    rw [pow_one,mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (size_space z)
      (le_max_right _ _) (norm_nonneg _) (size_pos _).le)
  | sq =>
    refine ⟨2,1,le_rfl,fun z => ?_⟩
    rw [one_mul,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (size_space z) _
  | add _ _ a b =>
    obtain ⟨n,C,c,u⟩ := a
    obtain ⟨m,D,d,v⟩ := b
    refine ⟨n+m,C+D,by linarith,fun z => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      ((u z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (size_one _) (by omega))
        (zero_le_one.trans c)))
      ((v z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (size_one _) (by omega))
        (zero_le_one.trans d))))
  | mul _ _ a b =>
    obtain ⟨n,C,c,u⟩ := a
    obtain ⟨m,D,d,v⟩ := b
    refine ⟨n+m,C*D,one_le_mul_of_one_le_of_one_le c d,fun z => ?_⟩
    rw [abs_mul,pow_add,mul_mul_mul_comm C D]
    exact mul_le_mul (u z) (v z) (abs_nonneg _) ((abs_nonneg _).trans (u z))
end Poly

end Ricci5.Kummer.AxisHeat
