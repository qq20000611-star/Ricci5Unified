import Ricci5.KummerA1Restrict
import Ricci5.KummerA2Graded

/-! # Building a jet from its space and time derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p : ℝ} {F G : Scalar} {k n : ℕ} {i : Dir} {w : Word}


theorem reg_of_order (f : Smooth D F) (b : C0 D a F) (v : 0 < k → Kt D a F)
    (d : ∀ i n, cost i+n ≤ k → Reg D a n (pd i F)) : Reg D a k F := by
  refine ⟨f,?_,?_⟩
  · intro w h
    induction w using List.reverseRecOn with
    | nil => exact b
    | append_singleton w i _ =>
      rw [jet_append]
      simp only [degree_append,degree_cons,degree_nil] at h
      exact (d i (k-cost i) (by omega)).base w (by omega)
  intro w h
  induction w using List.reverseRecOn with
  | nil => exact v h
  | append_singleton w i _ =>
    rw [jet_append]
    simp only [degree_append,degree_cons,degree_nil] at h
    exact (d i (k-cost i) (by omega)).clock w (by omega)

theorem reg0 (f : Smooth D F) (b : C0 D a F) : Reg D a 0 F :=
  reg_of_order f b (by omega) (fun i _ _ => by have := cost_one i; omega)

theorem reg1 (f : Smooth D F) (b : C0 D a F) (v : Kt D a F)
    (d : ∀ i, C0 D a (X i F)) : Reg D a 1 F := by
  apply reg_of_order f b (fun _ => v)
  intro i n j
  cases i with
  | none => rw [cost] at j; omega
  | some i =>
    rw [cost] at j
    exact (reg0 (f.partial (some i)) (d i)).lower (by omega)

theorem regNext (f : Smooth D F) (b : C0 D a F) (v : Kt D a F)
    (d : ∀ i, Reg D a (k+1) (X i F)) (t : Reg D a k (Dt F)) :
    Reg D a (k+2) F := by
  apply reg_of_order f b (fun _ => v)
  intro i n j
  cases i with
  | none => rw [cost] at j; exact t.lower (by omega)
  | some i => rw [cost] at j; exact (d i).lower (by omega)

end Ricci5.Kummer.AxisChart
