import Ricci5.EguchiHansonFrameDirections

/-! The left quaternion summand is preserved by the actual adapted
covariant derivative, including for fields given only by a local germ. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms
open LocalMetric FrameJet

namespace LeftForm

theorem zero : LeftForm 0 := by
  refine ⟨0,?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix]

variable {P Q : Mat4}

theorem add (p : LeftForm P) (q : LeftForm Q) : LeftForm (P+Q) := by
  obtain ⟨v,rfl⟩ := p
  obtain ⟨w,rfl⟩ := q
  refine ⟨v+w,?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix] <;> ring

theorem scale (p : LeftForm P) (s : ℝ) : LeftForm (s • P) := by
  obtain ⟨v,rfl⟩ := p
  refine ⟨s • v,?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix]

theorem sub (p : LeftForm P) (q : LeftForm Q) : LeftForm (P-Q) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using p.add (q.scale (-1))

theorem sum (A : Fin 4 → Mat4) (h : ∀ i, LeftForm (A i)) : LeftForm (∑ i, A i) := by
  rw [Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem bracket (p : LeftForm P) (q : LeftForm Q) : LeftForm (P*Q-Q*P) := by
  obtain ⟨v,rfl⟩ := p
  obtain ⟨w,rfl⟩ := q
  exact ⟨_,quaternion_commutator v w⟩

theorem frame (a r : ℝ) (i : Fin 4) : LeftForm (frameConnection a r i) := by
  refine Fin.cases zero (fun n => ?_) i
  exact (show LeftForm (generator n) from ⟨_,rfl⟩).scale _

theorem recover (h : LeftForm P) : P=quaternionMatrix (fun i => P i.succ 0) := by
  obtain ⟨v,rfl⟩ := h
  congr 1
  funext i
  fin_cases i <;> rfl

theorem nabla (a : ℝ) {H : Field} {x : Space4}
    (h : ∀ᶠ y in 𝓝 x, LeftForm (H y)) (i : Fin 4) : LeftForm (frameNabla a H i x) := by
  let v (y : Space4) := fun j : Fin 3 => H y j.succ 0
  have e : H=ᶠ[𝓝 x](fun y => quaternionMatrix (v y)) :=
    h.mono fun _ hy => hy.recover
  rw [frameNabla_germ a e]
  unfold frameNabla
  rw [add_sub_assoc]
  apply LeftForm.add _ ((frame a _ i).bracket ⟨v x,rfl⟩)
  refine ⟨(fun j => (fderiv ℝ (fun y => v y j) x) (frameDirection a x i)),?_⟩
  funext b k
  fin_cases b <;> fin_cases k <;> simp [quaternionMatrix,fderiv_fun_neg]

end LeftForm
end Ricci5.EguchiHanson.AngularForms
