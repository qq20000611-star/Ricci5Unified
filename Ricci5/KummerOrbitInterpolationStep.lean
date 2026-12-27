import Ricci5.KummerOrbitVariationCOne

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x v : C2} {r R L : ℝ} {f : C2 → E}

def shiftDiff (v : C2) (f : C2 → E) := (fun y => f (y+v)) - f

def LocalOrder (f : C2 → E) (x : C2) (r : ℝ) (k : ℕ) (L : ℝ) :=
  ∀ y ∈ closedBall x r, ContDiffAt ℝ k f y ∧ ‖iteratedFDeriv ℝ k f y‖ ≤ L

theorem LocalOrder.step {k : ℕ} (h : LocalOrder f x R (k+1) L)
    (hv : r + ‖v‖ ≤ R) : LocalOrder (shiftDiff v f) x r k (L * ‖v‖) := by
  intro y hy
  have a : y ∈ closedBall x R :=
    closedBall_subset_closedBall ((le_add_of_nonneg_right (norm_nonneg _)).trans hv) hy
  have b : y+v ∈ closedBall x R := by
    apply mem_closedBall.mpr
    have t := dist_triangle (y+v) y x
    rw [dist_eq_norm (y+v) y,add_sub_cancel_left] at t
    exact t.trans (by linarith only [hv,mem_closedBall.mp hy])
  have le : (k : WithTop ℕ∞) ≤ ↑(k+1:ℕ) := by exact_mod_cast Nat.le_succ k
  have l : ContDiffAt ℝ k (fun z => f (z+v)) y :=
    ((h _ b).1.of_le le).comp y (contDiffAt_id.add contDiffAt_const)
  have m := (h _ a).1.of_le le
  refine ⟨l.sub m,?_⟩
  rw [shiftDiff,iteratedFDeriv_sub_apply l m,iteratedFDeriv_comp_add_right]
  have e := (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (f:=iteratedFDeriv ℝ k f) (C:=L)
    (fun z hz => (h z hz).1.differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self k))
    (fun z hz => by rw [norm_fderiv_iteratedFDeriv];exact (h z hz).2) a b
  rwa [add_sub_cancel_left] at e

theorem LocalOrder.third (h : LocalOrder f x R 3 L) (hv : 3 * ‖v‖ ≤ R) :
    ‖f (x+(3:ℝ) • v) - (3:ℝ) • f (x+(2:ℝ) • v) + (3:ℝ) • f (x+v) - f x‖ ≤
      L * ‖v‖^3 := by
  have a := h.step (v:=v) (r:=2*‖v‖) (by linarith)
  have b := a.step (v:=v) (r:=‖v‖) (by linarith)
  have c := (b.step (v:=v) (r:=0) (by simp) x (mem_closedBall_self le_rfl)).2
  rw [norm_iteratedFDeriv_zero] at c
  have e : shiftDiff v (shiftDiff v (shiftDiff v f)) x =
      f (x+(3:ℝ) • v) - (3:ℝ) • f (x+(2:ℝ) • v) + (3:ℝ) • f (x+v) - f x := by
    simp only [shiftDiff,Pi.sub_apply,show (3:ℝ) = 2+1 by norm_num,add_smul,two_smul,one_smul,add_assoc]
    abel
  rwa [e,show L*‖v‖*‖v‖*‖v‖ = L*‖v‖^3 by ring] at c


theorem LocalOrder.samples (h : LocalOrder f x R 3 L)
    (hv : ‖v‖ ≤ r) (hr : 3*r ≤ R) (lp : 0 ≤ L) :
    ‖f x‖^2 ≤ 4 * (‖f (x+(3:ℝ) • v)‖^2 + 9 * ‖f (x+(2:ℝ) • v)‖^2 +
      9 * ‖f (x+(1:ℝ) • v)‖^2 + (L*r^3)^2) := by
  let A := f (x+(3:ℝ) • v)
  let B := (3:ℝ) • f (x+(2:ℝ) • v)
  let C := (3:ℝ) • f (x+v)
  have l : ‖A-B+C-f x‖ ≤ L*r^3 :=
    (h.third (v:=v) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 3) lp)
  have t : ‖f x‖ ≤ (‖A‖ + ‖B‖) + (‖C‖ + L*r^3) := by
    linarith only [l,norm_sub_le A B,norm_add_le (A-B) C,
      norm_sub_le (A-B+C) (A-B+C-f x),show ‖A-B+C-(A-B+C-f x)‖ = ‖f x‖ by rw [sub_sub_cancel]]
  have sq (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  apply (pow_le_pow_left₀ (norm_nonneg _) t 2).trans
  have e : ((‖A‖+‖B‖)+(‖C‖+L*r^3))^2 ≤ 4*(‖A‖^2+‖B‖^2+‖C‖^2+(L*r^3)^2) := by
    linarith only [sq (‖A‖+‖B‖) (‖C‖+L*r^3),sq ‖A‖ ‖B‖,sq ‖C‖ (L*r^3)]
  apply e.trans_eq
  unfold A B C
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<3),one_smul]
  ring

end Ricci5.Kummer.Forms.IndependentMarking
