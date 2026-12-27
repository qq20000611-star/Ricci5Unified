import Ricci5.EguchiHansonFibreOperator

/-! The two L² classes in a tensor equation automatically give L²
control of all three skew components and all three operator images. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
variable {ha : 0<a} {v w u b : Fibre ha} {F G : Fin 3 → Field}

theorem contract_nonneg (A : Mat4) : 0≤contract A A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem entry_sq_le (A : Mat4) (k l : Fin 4) : (A k l)^2≤contract A A := by
  rw [sq]
  exact (Finset.single_le_sum (f:=fun j => A j l*A j l)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f:=fun i => colDot A A i i) (fun i _ =>
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ l))

theorem block_entry_le {M : Fin 3 → Mat4} {A : Mat4} (h : ∀ i,LeftForm (M i))
    (e : A=∑ i,rightQuaternion (tensorAxis i)*M i) (i : Fin 3) (k l : Fin 4) :
    (M i k l)^2≤contract A A := by
  rw [e,axes_sum h h]
  exact (entry_sq_le _ _ _).trans (Finset.single_le_sum (f:=fun j => contract (M j) (M j))
    (fun j _ => contract_nonneg _) (Finset.mem_univ i))

theorem component_meas {A : EulerShell → Mat4} (m : ∀ k l, Measurable (fun y => A y k l))
    (i : Fin 3) (k l : Fin 4) : Measurable (fun y => component i (A y) k l) := by
  have v (j) : Measurable (fun y => projectVector (A y) i j) := by
    fin_cases i <;> fin_cases j <;>
      simp [projectVector,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] <;> fun_prop
  fin_cases k <;> fin_cases l <;> simp [component,quaternionMatrix,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;>
    first | exact measurable_const | exact v _ | exact (v _).neg

theorem fibre_meas (v : Fibre ha) (k l : Fin 4) :
    Measurable (fun y => fibreEntries v y k l) := by
  have c : Continuous (fun x : ℝ × Columns => adaptedEntries x.1 x.2 k l) := by
    simp only [adaptedEntries,Matrix.mul_apply,Matrix.transpose_apply,entries,Matrix.of_apply]
    have t (i j : Fin 4) : Continuous (fun x : ℝ × Columns => transition x.1 i j) := by
      fin_cases i <;> fin_cases j <;> simp [transition] <;> fun_prop
    fun_prop
  have m := (Lp.stronglyMeasurable v).comp_measurable (toOpen_meas ha)
  have q : StronglyMeasurable (fun y : EulerShell => y.2.2.2) :=
    (show Continuous (fun y : EulerShell => y.2.2.2) by fun_prop).stronglyMeasurable
  exact (c.comp_stronglyMeasurable (q.prodMk m)).measurable

theorem block_mem (v : Fibre ha) (M : EulerShell → Fin 3 → Mat4)
    (h : ∀ᵐ y ∂metricEndVolume a a, (∀ i,LeftForm (M y i)) ∧
        fibreEntries v y=∑ i,rightQuaternion (tensorAxis i)*M y i)
    (i : Fin 3) (k l : Fin 4) :
    MemLp (fun y => M y i k l) 2 (metricEndVolume a a) := by
  have m := (component_meas (fibre_meas v) i k l).aestronglyMeasurable (μ:=metricEndVolume a a)
  refine ((Lp.memLp v).comp_of_map (toOpen_meas ha).aemeasurable).of_le (m.congr ?_) ?_
  · filter_upwards [h] with y p
    rw [p.2,project_sum _ p.1]
  · filter_upwards [h] with y p
    have b := block_entry_le p.1 p.2 i k l
    rw [fibreEntries,adapted_inner,real_inner_self_eq_norm_sq] at b
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [Real.norm_eq_abs,sq_abs]; exact b)

end Ricci5.EguchiHanson.Link
