import Ricci5.KummerWeightedTest

/-! # Dyadic choice of a nearly extremal classical solution -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Weighted

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {J S A : Type} {p : Ultrafilter I} {b : Bool}
open AtlasHeat

theorem dyadic {v : Test J S} (e : ∃ B, v.Pass α B) (b : ¬v.Pass α 1) :
    ∃ r : ℝ, 1 ≤ r ∧ v.Pass α r ∧ ¬v.Pass α (r/2) := by
  classical
  obtain ⟨B,h⟩ := e
  obtain ⟨n,d⟩ := pow_unbounded_of_one_lt B (show (1:ℝ)<2 by norm_num)
  have f : ∃ n : ℕ, v.Pass α (2^n) := ⟨n,h.mono d.le⟩
  have t := Nat.find_spec f
  have j : Nat.find f ≠ 0 := by
    intro u
    rw [u,pow_zero] at t
    exact b t
  refine ⟨_,one_le_pow₀ (by norm_num),t,?_⟩
  obtain ⟨m,r⟩ := Nat.exists_eq_succ_of_ne_zero j
  have k := Nat.find_min f (m:=m) (by omega)
  rwa [r,pow_succ,mul_div_cancel_right₀ _ (by norm_num)]

structure Family (A H J S : Type) (α : ℝ) where
  size : A → ℝ
  test : A → H → Test J S
  solution : A → H → ℝ → Prop
  smooth : ∀ a x M, solution a x M → (test a x).Smooth
  finite : ∀ a x M, solution a x M → ∃ B, (test a x).Pass α B
  scale : ∀ a x M, solution a x M → ∀ r > 0, ∃ y, solution a y (r*M) ∧
    Test.Multiple r (test a x) (test a y)

variable {H₀ : Type} {a : A} {v : H₀} (B₀ : Family A H₀ J S α)

namespace Family

theorem normalize (q : B₀.solution a v M) (d : 0 ≤ M) (e : ¬(B₀.test a v).Pass α 1) :
    ∃ w N, 0 ≤ N ∧ N ≤ M ∧ B₀.solution a w N ∧
      (B₀.test a w).Pass α 1 ∧ ¬(B₀.test a w).Pass α (1/2) := by
  obtain ⟨r,j,h,u⟩ := dyadic (B₀.finite _ _ _ q) e
  have l := zero_lt_one.trans_le j
  obtain ⟨w,p,b⟩ := B₀.scale _ _ _ q r⁻¹ (by positivity)
  refine ⟨w,_,by positivity,mul_le_of_le_one_left d (inv_le_one_of_one_le₀ j),p,?_,?_⟩
  · simpa [l.ne'] using b.pass (inv_pos.mpr l).le (B₀.smooth _ _ _ q) h
  intro x
  have m := (b.inv (by positivity)).pass (by positivity) (B₀.smooth _ _ _ p) x
  exact u (by simpa [div_eq_mul_inv] using m)

end Family

end Ricci5.Weighted
