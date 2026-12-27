import Ricci5.KummerA2Costs

/-! # Cancellation for arbitrary mixed derivatives containing a spatial slot -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def HasSpace (w : Word) := ∃ i : Ix, some i ∈ w

variable {w : Word} {F L : Field} {j : Ix} {b C : ℝ}

theorem HasSpace.cons (h : HasSpace w) (i : Dir) : HasSpace (i::w) := by
  obtain ⟨j,p⟩ := h
  exact ⟨j,List.mem_cons_of_mem i p⟩
theorem HasSpace.head (j : Ix) (w : Word) : HasSpace (some j::w) :=
  ⟨j,List.mem_cons_self⟩

theorem jet_slot (l : Kernel L) (h : some j ∈ w) :
    ∃ H : Field, Kernel H ∧ jet L w = pd (some j) H := by
  induction w with
  | nil => simp at h
  | cons i v ih =>
    rcases List.mem_cons.mp h with e|e
    · subst i; exact ⟨_,l.jet v,rfl⟩
    obtain ⟨H,g,u⟩ := ih e
    exact ⟨_,g.pd i,by rw [jet_cons,u,pd_comm g.smooth]⟩

theorem cancelled_slot (l : Kernel L) (f : Data F) (s : HasSpace w) (d : 0 < b)
    (z : Y) {n : ℕ}
    (e : ∀ y, |sample b F z y - sample b (freeze F z.2) z y| ≤ C * size y ^ n) :
    |avg b (jet L w) F z| ≤ C * mass (jet L w) n := by
  obtain ⟨j,p⟩ := s
  obtain ⟨H,h,u⟩ := jet_slot l p
  rw [u]
  exact cancelled_estimate h f d j z C e

theorem size_rpow {p : ℝ} (k : p ≤ 2) (y : Y) : size y ^ p ≤ size y ^ 2 :=
  (Real.rpow_le_rpow_of_exponent_le (size_one y) k).trans_eq (Real.rpow_two _)

theorem size_rpow_prod {p q : ℝ} (k : p+q ≤ 2) (y : Y) :
    size y ^ p * size y ^ q ≤ size y ^ 2 := by
  rw [←Real.rpow_add (size_pos _)]
  exact size_rpow k y

end Ricci5.Kummer.AxisHeat
