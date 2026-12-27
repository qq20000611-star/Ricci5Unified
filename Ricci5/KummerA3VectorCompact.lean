import Ricci5.KummerA3ScalarTest

/-! # Compactness of lower-order terms from finite-dimensional vector samples -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
open scoped RealInnerProductSpace
namespace Fibre
open Metric
variable {D V : Type} [PseudoMetricSpace D] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {I : Type*} {u : I → D → V} {α H e : ℝ}
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p : Problem X Y Z} {ι : Type*}

variable [CompactSpace D] [FiniteDimensional ℝ V]

theorem of_vector {J : X → D → V} {c C : ℝ}
    (c0 : 0 < c) (C0 : 0 ≤ C)
    (b : ∀ w : closedBall (0:X) 1, ∀ x, ‖J w.val x‖ ≤ c)
    (k : ∀ w : closedBall (0:X) 1, ∀ x y, ‖J w.val x-J w.val y‖ ≤ c*dist x y)
    (estimate : ∀ w v e, 0 < e → BoxBound univ α (fun x => J w x-J v x) e →
      ‖p.N w-p.N v‖ ≤ C*e) : Lower p α := by
  have s := samples (u:=fun w : closedBall (0:X) 1 => J w.val) c0.le b k
  have h : 2*c ≤ 2*c+C := le_add_of_nonneg_right C0
  let := FiniteDimensional.proper ℝ (V →L[ℝ] ℝ)
  refine .samples (D:=D × UnitDual V) {
    sample := fun w => scalar (J w)
    C := 2*c+C
    pos := by positivity
    bounded := ⟨fun w x => (s.1 w x).trans h,fun w x y =>
      (s.2 w x y).trans (mul_le_mul_of_nonneg_right h dist_nonneg)⟩
    control := fun w v e u l j => (estimate w v e u (read_values l j)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) u.le) }

end Fibre

end Ricci5.Kummer.MovingCap
