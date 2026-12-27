import Ricci5.KummerCovariantScalarCurvature

/-! # Trace positivity from a metric orthonormal basis -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CovariantScalar

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
   {ι : Type*} [Fintype ι] {g F H : X → Form X} {B : X → Sharp X}
   {x y z : X} {f : X → ℝ} {r t : ℝ} {A : Form X} {R : Sharp X} {V : Jet X}
   {a : Frame X ι}

open Module (finrank)

theorem resolve {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (m : InnerProductSpace.Core ℝ E) :
    ∃ e : Fin (finrank ℝ E) → E, ∀ x, (∑ i, m.inner (e i) x • e i) = x := by
  let : NormedAddCommGroup E := m.toNormedAddCommGroup
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore m.toCore
  exact ⟨_,(stdOrthonormalBasis ℝ E).sum_repr'⟩

theorem ortho (m : V.Metric R) :
    ∃ a : Frame X (Fin (finrank ℝ X)), Green.Ortho a R := by
  let d : InnerProductSpace.Core ℝ X := {
    inner := fun x y => V.val x y
    conj_inner_symm := fun x y => m.base y x
    re_inner_nonneg := fun x => by
      change 0 ≤ V.val x x
      by_cases h : x = 0
      · simp [h]
      exact (m.positive x h).le
    add_left := fun x y z => by simp
    smul_left := fun x y c => by change V.val (c • x) y = c * V.val x y; simp
    definite := fun x e => by
      by_contra h
      exact (m.positive x h).ne' e }
  obtain ⟨v,l⟩ := resolve d
  exact ⟨⟨v,fun i => V.val (v i),l⟩,fun i => m.left _⟩

theorem positive (a : Frame X ι) (m : V.Metric R) (h : ∀ x, 0 ≤ A x x) :
    0 ≤ a.trace R A := by
  obtain ⟨b,e⟩ := ortho m
  rw [a.independent b]
  exact Finset.sum_nonneg (fun i _ => by rw [e i]; apply h)

omit [FiniteDimensional ℝ X] in
theorem nonneg (m : V.Metric R) (l : Dual X) : 0 ≤ l (R l) := by
  by_cases h : R l = 0
  · simp [h]
  have u := m.positive (R l) h
  rw [m.right] at u
  exact u.le

end Ricci5.CovariantScalar
