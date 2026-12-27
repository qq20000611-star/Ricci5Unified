import Ricci5.KummerA1FirstScale

/-! # Classifying parabolic words through degree two -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}



theorem nil_of_degree (e : degree w = 0) : w = [] := by
  cases w with
  | nil => rfl
  | cons i w => rw [degree_cons] at e; have := cost_one i; omega

theorem singleton_of_degree (e : degree w = 1) : ∃ i, w = [some i] := by
  cases w with
  | nil => contradiction
  | cons i v =>
    rw [degree_cons] at e
    have h := cost_one i
    rw [nil_of_degree (w:=v) (by omega)]
    cases i with
    | none => rw [cost] at e; omega
    | some i => exact ⟨i,rfl⟩

theorem pair_of_degree (e : degree w = 2) :
    w = [none] ∨ ∃ i j, w = [some i,some j] := by
  cases w with
  | nil => contradiction
  | cons i v =>
    rw [degree_cons] at e
    cases i with
    | none =>
      rw [cost] at e
      exact Or.inl (congrArg _ (nil_of_degree (by omega)))
    | some i =>
      rw [cost] at e
      obtain ⟨j,rfl⟩ := singleton_of_degree (w:=v) (by omega)
      exact Or.inr ⟨i,j,rfl⟩

/-- Uniform estimates in the original independent variables. The field may
depend on the centre, for instance after freezing the linear normal jet. -/
def Boxes (D : Set Y) (a : ℝ) (k : ℕ) (q : ℝ) (A : Y → Scalar) :=
  ∃ C, 0 < C ∧ ∀ z, Good D z → Scaled (back z) (jet (A z)) k a q (rad z) C

abbrev Scales (D : Set Y) (a : ℝ) (k : ℕ) (q : ℝ) (F : Scalar) :=
  Boxes D a k q (fun _ => F)

theorem product_mono {t : ℝ} (g : Good D z) (e : c ≤ t) :
    c * rad z^q ≤ t * rad z^q :=
  mul_le_mul_of_nonneg_right e (Real.rpow_nonneg g.pos.le _)

end Ricci5.Kummer.AxisChart
