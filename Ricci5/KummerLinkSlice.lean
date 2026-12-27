import Ricci5.KummerLinkRows

/-! Slice integrals of the wedge product and of the round tangential quadratic form. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


def density (u : Form) (z : Angle) :=
  (exterior u 0 z ^ 2 + sin z.1 ^ 2 * exterior u 1 z ^ 2 +
    (exterior u 2 z + cos z.1 * exterior u 1 z)^2) / sin z.1

variable {ι : Type*} (s : Finset ι) (w : ι → Wave)

theorem pair_int (r : Bool) (a b : ι → ℝ) :
    IntegrableOn (fun y => synth s w r a y * synth s w r b y) square :=
  ((synth_cont s w r a).mul (synth_cont s w r b)).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

theorem wedge_slice (hs : SeriesOK s w) (x : ℝ) (hx : x ∈ polar) :
    (∫ y in square, dot (form s w) (exterior (form s w)) (x,y)) =
      ∑ i ∈ s, weight (w i) * hel (w i).b (w i).m (w i).n x := by
  simp only [dot, rowX s w x, rowY s w x hx, rowLast s w x hx]
  have e : form s w 2 = (fun z => synth s w true (fun i => (w i).b.C z.1) z.2) := rfl
  simp only [e]
  simp only [form, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [integral_add ((pair_int s w _ _ _).fun_add (pair_int s w _ _ _)) (pair_int s w _ _ _),
    integral_add (pair_int s w _ _ _) (pair_int s w _ _ _)]
  simp only [diagonal s w hs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold hel H first second lastRow
  ring

theorem energy_slice (hs : SeriesOK s w) (x : ℝ) (hx : x ∈ polar) :
    (∫ y in square, density (form s w) (x,y)) =
      ∑ i ∈ s, weight (w i) * eng (w i).b (w i).m (w i).n x := by
  simp only [density, rowZ s w x hx]
  simp only [rowX s w x, rowY s w x hx, sq]
  rw [integral_div, integral_add ((pair_int s w _ _ _).fun_add
    ((pair_int s w _ _ _).const_mul _)) (pair_int s w _ _ _),
    integral_add (pair_int s w _ _ _) ((pair_int s w _ _ _).const_mul _), integral_const_mul]
  simp only [diagonal s w hs, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold eng E first second third
  ring


end Ricci5.EguchiHanson.Link.Mode
