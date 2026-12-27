import Ricci5.KummerOuterVanishing

/-! # Liouville theorem at a nonintegral parabolic degree on a punctured five-space -/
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

theorem stationary (h : Coherent U)
    (e : ∀ i, ∀ y : Y, y.1 ≤ T → U (i::w) y = 0)
    (p : z.1 ≤ T) (q : y.1 ≤ T) : U w z = U w y := by
  have v : U w z = U w (z.1,y.2) := by
    have b := space_mean (F:=U w) (D:=fun i => U (some i::w)) (t:=z.1)
      (x:=y.2) (y:=z.2) (fun i => (h (some i) w).spatial _) (C:=0) le_rfl
      (h:=‖z.2-y.2‖) le_rfl (fun i x _ => by rw [e _ (z.1,x) p,abs_zero])
    rw [zero_mul,mul_zero] at b
    exact sub_eq_zero.mp (abs_nonpos_iff.mp b)
  have k := real_segment ((h none w).temporal y.2) (u:=y.1) (v:=z.1) (C:=0) (by
    intro t l
    have a : t ≤ T := l.2.trans (max_le q p)
    rw [e _ _ a,abs_zero])
  rw [zero_mul] at k
  exact v.trans (sub_eq_zero.mp (abs_nonpos_iff.mp k))

def Truncated (U : Tower) (T : ℝ) (n : ℕ) :=
  ∀ w, n < degree w → ∀ z : Y, z.1 ≤ T → U w z = 0

theorem determine (a : Coherent U) (b : Truncated U T n) (k : z.1 ≤ T)
    (d : ∀ w, degree w ≤ n → U w z = 0) : ∀ w, ∀ y : Y, y.1 ≤ T → U w y = 0 := by
  have r (m : ℕ) : ∀ w, n < degree w + m → ∀ y : Y, y.1 ≤ T → U w y = 0 := by
    induction m with
    | zero => exact b
    | succ m ih =>
      intro w e y h
      by_cases t : n < degree w
      · exact b _ t y h
      refine (stationary a ?_ h k).trans (d w (le_of_not_gt t))
      intro i
      apply ih
      rw [degree_cons]
      have : 1 ≤ cost i := by cases i <;> simp [cost]
      omega
  exact fun w => r (n+1) w (by omega)

theorem Ancient.truncated (r : Ancient T F) (f : Power F d c M) (h : c < n+1) :
    Truncated (lift 1 F) T n := by
  intro w l z a
  exact r.high f a (h.trans_le (by exact_mod_cast l))

theorem punctured (r : Ancient 0 F) (f : Power F 0 c M) (l : (n:ℝ) < c) (h : c < n+1)
    (a : z.1 < 0) (e : 0 < radius 0 z) : F z = 0 := by
  rw [← r.identity a e one_pos,← lift_value]
  exact determine (lift_along one_pos r.order) (r.truncated f h) (z:=0) le_rfl
    (fun _ k => r.low f ((Nat.cast_le.mpr k).trans_lt l)) _ _ a.le

end Ricci5.Outer
