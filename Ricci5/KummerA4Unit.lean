import Ricci5.KummerA5BoxNorm
import Ricci5.KummerA4Amplitude

/-! # The normalized solution in the literal unit-size backward box -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {u v : Point} {L : ℝ}

theorem box_close (d : 0 < L) (u : Point) (i : v ∈ Qbox 1) :
    Close u (boxMap u L v) L ∧ (boxMap u L v).1 ≤ u.1 := by
  have j := i.2
  have k := i.1.le
  norm_num at j
  simp only [boxMap]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [add_sub_cancel_left,abs_mul,abs_of_pos d]; exact mul_le_of_le_one_right d.le k
  · rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg L)]
    exact mul_le_of_le_one_right (sq_nonneg _) (abs_le.mpr ⟨j.1,j.2.trans zero_le_one⟩)
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) j.2)

namespace Mirror

variable {z r A : ℝ} {hz : z ∈ Ioo 0 Real.pi} {W : Phase}

theorem Normalized.unit (a : Normalized p z r W u) (k : ∀ i, Classical p (W i)) (i : Fin 2) :
    BoxDeriv 1 (rescaled u (scale p z r u) (W i)) ∧
      Full (Qbox 1) (rescaled u (scale p z r u) (W i)) p.α 0 1 (3*mag W u) := by
  have l : boxMap u (scale p z r u) '' Qbox 1 ⊆ cyl p u (2*scale p z r u) := by
    rintro _ ⟨v,t,rfl⟩
    exact a.fit _ (box_close a.pos u t).1 (box_close a.pos u t).2
  have f := (a.control.norm.full i).restrict l
  have s := (full_coordinates a.pos).mp f
  rw [Real.rpow_zero,mul_one] at s
  exact ⟨(k i).rescale zero_lt_one fun _ h => (l (mem_image_of_mem _ h)).1,s⟩

theorem Normalized.corrected_unit {e : Errors p (.pair z hz)}
    (a : Normalized p z r (corrected A e) u) (i : Fin 2) :
    BoxDeriv 1 (rescaled u (scale p z r u) (corrected A e i)) ∧
      Full (Qbox 1) (rescaled u (scale p z r u) (corrected A e i))
        p.α 0 1 (3*mag (corrected A e) u) :=
  a.unit (fun j => (corrected_regular A e j).forward.deriv) i

end Mirror

end Ricci5.Kummer.Terminal
