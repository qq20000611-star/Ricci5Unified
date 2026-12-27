import Ricci5.KummerA5ExteriorRoots

/-! # Exactly n distinct real Hermite roots with strict interlacing -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {a : ℝ} {n : ℕ}

theorem root_step (h : 0 < a) (d : (rootsH a n).Nonempty) :
    (rootsH a n).card + 1 ≤ (rootsH a (n+1)).card := by
  let S := rootsH a n
  let T := rootsH a (n+1)
  obtain ⟨x,l,z⟩ := next_left h (mem_rootsH.mp (S.min'_mem d))
  choose! g b k j using fun y (e : y ∈ S) => next_nearest h e
  have t : Set.InjOn g ↑S := by
    intro u m v i e
    rcases lt_trichotomy u v with q|q|q
    · exact ((j u m v i q).trans (k v i)).ne e |>.elim
    · exact q
    exact ((j v i u m q).trans (k u m)).ne e.symm |>.elim
  have p : x ∉ S.image g := by
    intro e
    obtain ⟨y,u,f⟩ := Finset.mem_image.mp e
    exact (l.trans_le (S.min'_le _ u) |>.trans (k _ u)).ne f.symm
  have e : insert x (S.image g) ⊆ T := by
    intro y m
    rcases Finset.mem_insert.mp m with rfl|u
    · exact mem_rootsH.mpr z
    obtain ⟨w,i,rfl⟩ := Finset.mem_image.mp u
    exact b _ i
  have r := Finset.card_le_card e
  rw [Finset.card_insert_of_notMem p,Finset.card_image_of_injOn t] at r; exact r

theorem real_root_count (h : 0 < a) (n : ℕ) : (rootsH a n).card = n := by
  induction n with
  | zero => exact Nat.eq_zero_of_le_zero (rootsH_bound _ _)
  | succ n ih =>
    refine le_antisymm (rootsH_bound _ _) ?_
    cases n with
    | zero => exact Finset.card_pos.mpr ⟨0,by simp⟩
    | succ n =>
      have s := root_step h (n:=n+1) (Finset.card_pos.mp (by omega))
      omega

theorem rootsH_nonempty (h : 0 < a) (n : ℕ) (d : 0 < n) : (rootsH a n).Nonempty :=
  Finset.card_pos.mp ((real_root_count h n).symm ▸ d)

theorem interlace (h : 0 < a) (n : ℕ) :
    (rootsH a n).card = n ∧ (rootsH a (n+1)).card = n+1 ∧
    (∀ x ∈ rootsH a n, polyJet n 1 (-a) x ≠ 0 ∧ H a (n+1) x ≠ 0) ∧
    (∀ x ∈ rootsH a n, ∀ y ∈ rootsH a n, x < y →
      ∃ z ∈ Ioo x y, z ∈ rootsH a (n+1)) ∧
    (∀ x ∈ rootsH a (n+1), ∀ y ∈ rootsH a (n+1), x < y →
      ∃ z ∈ Ioo x y, z ∈ rootsH a n) := by
  simp only [mem_rootsH]
  exact ⟨real_root_count h _,real_root_count h _,fun x e =>
    ⟨simple_H h e,fun g => no_common_heat_root (neg_ne_zero.mpr h.ne') n x ⟨e,g⟩⟩,
    fun _ e _ g l => next_between h l e g,fun _ e _ g l => prev_between _ l e g⟩

end Ricci5.Kummer.Terminal
