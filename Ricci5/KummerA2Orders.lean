import Ricci5.KummerA2Rough

/-! # Classification of words of small parabolic degree -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {w : Word}
theorem word_zero (h : degree w = 0) : w = [] := by
  cases w with
  | nil => rfl
  | cons i w => rw [degree_cons] at h; have := cost_one i; omega

theorem word_one (h : degree w = 1) : ∃ i : Ix, w = [some i] := by
  cases w with
  | nil => simp at h
  | cons i w =>
    cases i with
    | none => simp [cost] at h; omega
    | some i =>
      exact ⟨i,by rw [word_zero (w:=w) (by simp [cost] at h; exact h)]⟩

theorem short (h : degree w ≤ 1) : w = [] ∨ ∃ i : Ix, w = [some i] := by
  rcases Nat.eq_zero_or_pos (degree w) with u|u
  · exact .inl (word_zero u)
  · exact .inr (word_one (by omega))

theorem second_order (h : degree w = 2) : w = dt ∨ HasSpace w := by
  cases w with
  | nil => simp at h
  | cons i w =>
    cases i with
    | some i => exact .inr (.head i w)
    | none =>
      rw [degree_cons,cost] at h
      left; rw [word_zero (w:=w) (by omega)]; rfl

theorem classify_three (h : degree w ≤ 3) :
    w = [] ∨ w = dt ∨ (∃ i : Ix, w = [some i,none]) ∨
      (∃ (u : Word) (i : Ix), w = u ++ [some i]) := by
  induction w using List.reverseRecOn with
  | nil => exact .inl rfl
  | append_singleton u i _ =>
    cases i with
    | some i => exact .inr (.inr (.inr ⟨u,i,rfl⟩))
    | none =>
      simp only [degree_append,degree_cons,cost,degree_nil] at h
      rcases short (w:=u) (by omega) with rfl|⟨i,rfl⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl ⟨i,rfl⟩))

end Ricci5.Kummer.AxisHeat
