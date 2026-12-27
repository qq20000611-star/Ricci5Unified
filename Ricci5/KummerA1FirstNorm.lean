import Ricci5.KummerA1LowDegree

/-! # First-order estimates for families with a frozen centre -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}



theorem boxes_one {A : Y → Scalar}
    (b : ∃ C, 0 < C ∧ ∀ z, Good D z → Bdd (back z) (A z) (C*rad z^q))
    (d : ∀ i, ∃ C, 0 < C ∧ ∀ z, Good D z → Bdd (back z) (X i (A z)) (C*rad z^(q-1)))
    (h : ∀ i, ∃ C, 0 < C ∧ ∀ z, Good D z → Osc (back z) (X i (A z)) a (C*rad z^(q-1-a)))
    (t : ∃ C, 0 < C ∧ ∀ z, Good D z → Tick (back z) (A z) (1+a) (C*rad z^(q-1-a))) :
    Boxes D a 1 q A := by
  obtain ⟨B₀,b₀,u⟩ := b
  obtain ⟨C,c,v⟩ := finite_constant (p:=fun i C => ∀ z, Good D z →
    Bdd (back z) (X i (A z)) (C*rad z^(q-1)))
    (fun _ _ _ k e z g => (k z g).mono (product_mono g e)) (fun i => (d i).imp fun _ j => j.2)
  obtain ⟨M,m,j⟩ := finite_constant (p:=fun i C => ∀ z, Good D z →
    Osc (back z) (X i (A z)) a (C*rad z^(q-1-a)))
    (fun _ _ _ k e z g => (k z g).mono (product_mono g e)) (fun i => (h i).imp fun _ j => j.2)
  obtain ⟨L,l,k⟩ := t
  refine ⟨B₀+C+M+L,by positivity,fun z g => ⟨?_,?_,?_⟩⟩
  · intro w e
    rcases e.eq_or_lt with e|e
    · obtain ⟨i,rfl⟩ := singleton_of_degree e
      simp only [degree_cons,degree_nil,cost,add_zero,Nat.cast_one]
      exact (v i z g).mono (product_mono g (by linarith))
    rw [nil_of_degree (w:=w) (by omega)]
    simp only [degree_nil,Nat.cast_zero,sub_zero]
    exact (u z g).mono (product_mono g (by linarith))
  · intro w e
    obtain ⟨i,rfl⟩ := singleton_of_degree e
    rw [Nat.cast_one]
    exact (j i z g).mono (product_mono g (by linarith))
  intro w e
  rw [nil_of_degree (w:=w) (by omega),Nat.cast_one]
  exact (k z g).mono (product_mono g (by linarith))

theorem Loc1.norm (h : Loc1 D a q F) : Scales D a 1 q F :=
  boxes_one h.b (fun i => (h.dx i).b) (fun i => (h.dx i).osc) h.tick

end Ricci5.Kummer.AxisChart
