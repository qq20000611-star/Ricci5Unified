import Ricci5.KummerA5Modes

/-! # A continuous linear isomorphism onto the complete terminal jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def table (p : Params) (b : Pattern) (c : ℝ) : Coeff p →ₗ[ℝ] Coeff p where
  toFun y j := fourier p b y j (event p c)
  map_add' := by intros; ext; simp only [map_add,Pi.add_apply]
  map_smul' := by intros; ext; simp

theorem table_apply (p : Params) (b : Pattern) (c : ℝ) (v : Coeff p) (j : Fin (p.k+1)) :
    table p b c v j = fourier p b v j (event p c) := rfl

theorem table_deriv (p : Params) (b : Pattern) (c : ℝ) (v : Coeff p) (j : Fin (p.k+1)) :
    table p b c v j = iteratedDeriv j (synth p b v) c := by
  rw [table_apply,event,(fourier_smooth p b v).trace,fourier_final]

variable {p : Params} {b : Pattern} {c : ℝ}

theorem column (a : b.atEvent c) (d : Fin (p.k+1)) :
    ∃ v : Coeff p, table p b c v d ≠ 0 ∧ ∀ j < d, table p b c v j = 0 := by
  obtain ⟨v,e⟩ := terminal_mem (p:=p) b (show d.val ≤ p.k by omega)
  refine ⟨v,?_,?_⟩
  · rw [table_deriv,e,Pattern.diagonal a _ _ le_rfl,ite_eq_left rfl]
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (a.nonzero _)
  intro j h
  rw [table_deriv,e,Pattern.diagonal a _ _ (Fin.le_def.mp h.le),ite_eq_right (Fin.lt_def.mp h).ne]

theorem interpolate_part (a : b.atEvent c) (w : Coeff p) (n : ℕ) (l : n ≤ p.k+1) :
    ∃ v : Coeff p, ∀ j : Fin (p.k+1), j.val < n → table p b c v j = w j := by
  induction n with
  | zero => exact ⟨0,fun _ e => (Nat.not_lt_zero _ e).elim⟩
  | succ n ih =>
    let i : Fin (p.k+1) := ⟨n,l⟩
    obtain ⟨v,h⟩ := ih (by omega)
    obtain ⟨u,d,e⟩ := column a i
    let r := (w i-table p b c v i)/table p b c u i
    refine ⟨v+r • u,fun j x => ?_⟩
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases (show j ≤ i from Nat.le_of_lt_succ x).eq_or_lt with m|m
    · subst j; unfold r; rw [div_mul_cancel₀ _ d]; ring
    rw [h _ m,e _ m,mul_zero,add_zero]

theorem table_bijective (p : Params) (a : b.atEvent c) :
    Function.Bijective (table p b c) := by
  have s : Function.Surjective (table p b c) := by
    intro v
    obtain ⟨u,h⟩ := interpolate_part a v (p.k+1) le_rfl
    exact ⟨u,funext fun j => h j j.isLt⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr s,s⟩

def solveTable (p : Params) (b : Pattern) : Coeff p ≃L[ℝ] Coeff p :=
  (LinearEquiv.ofBijective (table p b b.center)
    (table_bijective p b.atCenter)).symm.toContinuousLinearEquiv

@[simp] theorem solveTable_apply (p : Params) (b : Pattern) (w : Coeff p) :
    table p b b.center (solveTable p b w) = w :=
  (solveTable p b).symm_apply_apply w

theorem synth_injective (p : Params) (b : Pattern) : Function.Injective (synth p b) := by
  intro x y h
  apply (table_bijective p b.atCenter).1
  ext j; rw [table_deriv,table_deriv,h]

theorem fourier_injective (p : Params) (b : Pattern) (t : ℝ) {x y : Coeff p}
    (a : ∀ z, fourier p b x 0 (t,z) = fourier p b y 0 (t,z)) : x = y := by
  have h := funext a
  rw [fourier_trace,fourier_trace] at h
  ext j
  exact mul_right_cancel₀ (multiplier_pos p (b.freq j) t).ne' (congrFun (synth_injective _ _ h) j)

end Ricci5.Kummer.Terminal
