import Ricci5.KummerA2Removable

/-! # Axis traces from lower derivatives and from absolutely summable differentiated packets -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

/-- The tower `W` represents an actual third-order jet of `U` at `z`.
Only the derivatives through order two need to exist on a neighbourhood. -/
structure Represents (T : ℝ) (U W : Tower) (z : Y) : Prop where
  lower : ∀ w, degree w ≤ 2 → U w z = W w z
  space : ∀ w, degree w = 2 → ∀ i : Ix,
    HasDerivAt (fun s => U w (line z (dir (some i)) s)) (W (some i::w) z) 0
  time : ∀ w, degree w = 1 →
    HasDerivWithinAt (fun t => U w (t,z.2)) (W (none::w) z) (Icc 0 T) z.1

variable {U W : Tower} {T : ℝ} {z : Y}

theorem Removable.represents (h : Removable T (U-W) z) (x : z ∈ slab T)
    (v : Jets univ W 3) : Represents T U W z := by
  have e : U-W+W=U := sub_add_cancel _ _
  refine ⟨fun w j => sub_eq_zero.mp (h.zero w j),?_,?_⟩
  · intro w j i
    have l := v.space w (by omega) i z.1 trivial z.2
    have g : HasDerivAt (fun u => W w (line z (dir (some i)) u)) (W (some i::w) z) 0 := by
      simpa only [space_line] using! l
    have b := (h.spatial x w j i).add g
    rw [zero_add] at b
    rw [←e]; exact b
  · intro w j
    have g := (v.time w (by omega) z.2 z.1 trivial).mono (subset_univ (Icc 0 T))
    have b := (h.temporal w j).add g
    rw [zero_add] at b
    rw [←e]; exact b

variable {r : Radius} {a θ M B : ℝ} {F : Field}

namespace Weighted
variable (f : Weighted r T a θ M F) (d : 0 < B)
include f d

theorem trace_sum (x : z ∈ r.axis) (w : Word) (l : degree w ≤ 3) :
    HasSum (fun n => piece (scale B n) F w z) (whitney r B F w z) := by
  have q (n) : reconstruction r F (scale B n) w z = piece (scale B n) F w z :=
    rebuild_in (scale_pos d n) f.rough.data
      (show r.ρ z.2 < scale B n by rw [show r.ρ z.2 = 0 from x]; exact scale_pos d n) w
  have c := (f.rebuildSum d l z).hasSum
  change HasSum _ (whitney r B F w z) at c
  simpa only [q] using! c

theorem represents (k : T ≤ B^2) (x : z ∈ r.axis) (t : z ∈ slab T) :
    Represents T (roughJet B F) (whitney r B F) z :=
  (f.removable d k x t).represents t (f.rebuild d).jets
end Weighted

end Ricci5.Kummer.AxisHeat
