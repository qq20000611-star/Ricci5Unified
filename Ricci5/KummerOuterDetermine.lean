import Ricci5.KummerOuterProfile

/-! # Recovering a complete caloric tower from finitely many spatial jet coordinates -/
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

variable {s t : ℝ}

theorem letters_of_free (p : none ∉ w) : ∃ l, w = letters l := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons i w h =>
    cases i with
    | none => simp at p
    | some j =>
      obtain ⟨l,rfl⟩ := h (by simpa using p)
      exact ⟨j::l,rfl⟩

theorem Profile.from_space (r : Profile U T n s) (k : z.1 ≤ T)
    (e : ∀ l, U (letters l) z = 0) (w : Word) : U w z = 0 := by
  have aux (j : ℕ) : ∀ w : Word, w.count none ≤ j → U w z = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro u d
      by_cases h : none ∈ u
      · obtain ⟨l,v,rfl⟩ := List.append_of_mem h
        have p : (l ++ none :: v).Perm ((l++v)++[none]) :=
          List.perm_middle.trans (List.perm_append_comm (l₁:=[none]) (l₂:=l++v))
        rw [r.swap p,r.heat _ _ k]
        apply Finset.sum_eq_zero
        intro i _
        apply ih _ _ _ le_rfl
        simp [List.count_append] at d ⊢
        omega
      obtain ⟨l,rfl⟩ := letters_of_free h
      exact e _
  exact aux _ _ le_rfl

def readout (t : ℝ) (n : ℕ) (s : ℝ) : Tower →ₗ[ℝ] (Key n s → ℝ) where
  toFun U p := U (letters (spell p.val)) (t,0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Profile.determine (r : Profile U T n s) (p : t ≤ T) (h : readout t n s U = 0) :
    ∀ w, ∀ y : Y, y.1 ≤ T → U w y = 0 := by
  apply Outer.determine r.along r.high (z:=(t,0)) p
  intro w _
  apply r.from_space p _ w
  intro l
  by_cases b : n < degree (letters l)
  · exact r.high _ b _ p
  by_cases q : s * inversion.char (letters l) = 1
  · let u : Key n s := ⟨multi l,by rw [weight_multi,sign_multi]; exact ⟨le_of_not_gt b,q⟩⟩
    rw [← r.swap (spell_perm l)]
    exact congrFun h u
  simpa using r.flip.axis _ q 0 t

end Ricci5.Outer
