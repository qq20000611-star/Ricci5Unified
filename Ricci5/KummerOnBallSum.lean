import Ricci5.KummerTargetBounds
import Ricci5.KummerOnBallTools

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The common value, gradient, Hessian and Hölder bounds add on a
fixed closed ball, including for the empty sum. -/
noncomputable section
namespace Ricci5.Kummer.Schauder.SecondOrder
variable {o : E} {r α : ℝ}

theorem OnBall.add {u v : E → E} {B D : ℝ}
    (h : OnBall u o r α B) (k : OnBall v o r α D) :
    OnBall (u + v) o r α (B + D) := by
  have neg : OnBall (-v) o r α D := by simpa using! k.smul (-1)
  simpa only [sub_neg_eq_add] using h.sub neg

theorem OnBall.sum {ι : Type} (s : Finset ι) {v : ι → E → E} {M : ι → ℝ}
    (b : ∀ i ∈ s, OnBall (v i) o r α (M i)) :
    OnBall (fun x => ∑ i ∈ s, v i x) o r α (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using OnBall.zero o r α
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (b i (Finset.mem_insert_self i s)).add
      (ih fun j hj => b j (Finset.mem_insert_of_mem hj))

end Ricci5.Kummer.Schauder.SecondOrder
