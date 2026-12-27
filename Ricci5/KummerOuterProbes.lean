import Ricci5.KummerOuterIndex

/-! # Choosing simultaneous scalar tests by decreasing the rank of a finite jet map -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

open Module
section
variable {A B I : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [FiniteDimensional ℝ B] (J : A →ₗ[ℝ] B) (L : I → A →ₗ[ℝ] ℝ)

theorem finite_tests (V : Submodule ℝ A)
    (h : ∀ a ∈ V, J a = 0 → ∀ i, L i a = 0) :
    ∃ S : Finset I, S.card ≤ finrank ℝ (V.map J) ∧
      ∀ a ∈ V, (∀ i ∈ S, L i a = 0) → ∀ i, L i a = 0 := by
  classical
  suffices ∀ k : ℕ, ∀ W : Submodule ℝ A, W ≤ V → finrank ℝ (W.map J) ≤ k →
      ∃ S : Finset I, S.card ≤ k ∧ ∀ a ∈ W, (∀ i ∈ S, L i a = 0) → ∀ i, L i a = 0 from
    this _ V le_rfl le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W e b
    by_cases z : ∀ a ∈ W, ∀ i, L i a = 0
    · exact ⟨∅,by simp,fun a u _ => z a u⟩
    push Not at z
    obtain ⟨x,hx,i,q⟩ := z
    let D := W ⊓ LinearMap.ker (L i)
    have j : D ≤ W := inf_le_left
    have d : D.map J < W.map J := by
      refine lt_of_le_not_ge (Submodule.map_mono j) fun t => ?_
      obtain ⟨y,m,l⟩ := t (show J x ∈ W.map J from ⟨x,hx,rfl⟩)
      have v := h (x-y) (e (W.sub_mem hx m.1)) (by rw [map_sub,l,sub_self]) i
      rw [map_sub,LinearMap.mem_ker.mp m.2,sub_zero] at v
      exact q v
    have s := (Submodule.finrank_lt_finrank_of_lt d).trans_le b
    obtain ⟨S,p,u⟩ := ih _ s D (j.trans e) le_rfl
    exact ⟨insert i S,(Finset.card_insert_le _ _).trans (by omega),fun a ha g =>
      u a ⟨ha,LinearMap.mem_ker.mpr (g _ (Finset.mem_insert_self _ _))⟩
        (fun m l => g m (Finset.mem_insert_of_mem l))⟩
end

end Ricci5.Outer
