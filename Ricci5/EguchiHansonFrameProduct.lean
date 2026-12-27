import Ricci5.EguchiHansonFrameDirections

/-! Product rule with the moving coframe. Its derivative and the
connection combine to give the symmetric torsion-free correction. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a : ℝ} {x : Space4}

def correction (a : ℝ) (x : Space4) (l p q : Fin 4) : ℝ :=
  partialDeriv (fun y => co a y l q) p x+∑ j, conn a p x l j*co a x j q

theorem symmetric (ha : 0<a) (hx : x∈chart a) (l p q : Fin 4) :
    correction a x l p q=correction a x l q p := by
  have e := cartan_equation ha hx.1 l p q
  simp only [exterior,wedge,Finset.sum_sub_distrib] at e
  simp only [correction,conn_eq,co,Matrix.of_apply]
  linarith only [e]

theorem cov_co (ha : 0<a) (hx : x∈chart a) {N : Fin 4 → Field}
    (h : ∀ j, FD (N j) x) (p q : Fin 4) :
    cov (conn a) (fun y => ∑ j, co a y j q • N j y) p x=
      (∑ j, partialDeriv (fun y => co a y j q) p x • N j x)+
      ∑ j, co a x j q • cov (conn a) (N j) p x := by
  have d (j) : DifferentiableAt ℝ (fun y => co a y j q) x := adapted_differentiable ha hx.1 j q
  have diff : matPartial (fun y => ∑ j, co a y j q • N j y) p x=
      (∑ j, partialDeriv (fun y => co a y j q) p x • N j x)+
       ∑ j, co a x j q • matPartial (N j) p x := by
    funext b k
    simp only [matPartial,Matrix.sum_apply,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
    rw [partial_sum_at (f:=fun j y => co a y j q*N j y b k) (fun j => (d j).mul (h j b k))]
    simp_rw [partial_mul_at (d _) (h _ b k)]
    rw [Finset.sum_add_distrib]
  unfold cov
  rw [diff]
  simp only [Matrix.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_add,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel

theorem cov_twice (ha : 0<a) (hx : x∈chart a) {H : Field}
    (h : ∀ j, FD (frameNabla a H j) x) (p q : Fin 4) :
    cov (conn a) (cov (conn a) H q) p x=
      (∑ j, partialDeriv (fun y => co a y j q) p x • frameNabla a H j x)+
      ∑ j, co a x j q • ∑ i, co a x i p • frameNabla a (frameNabla a H j) i x := by
  have e : cov (conn a) H q=ᶠ[𝓝 x](fun y => ∑ j, co a y j q • frameNabla a H j y) := by
    filter_upwards [(isOpen_chart a).mem_nhds hx] with y hy
    exact cov_in_frame ha hy H q
  have g : cov (conn a) (cov (conn a) H q) p x=
      cov (conn a) (fun y => ∑ j, co a y j q • frameNabla a H j y) p x := by
    have extcov {A B : Field} (r : A=ᶠ[𝓝 x]B) : cov (conn a) A p x=cov (conn a) B p x := by
      unfold cov
      rw [matPartial_germ r,r.eq_of_nhds]
    exact extcov e
  rw [g,cov_co ha hx h]
  simp_rw [cov_in_frame ha hx]

end Ricci5.EguchiHanson.AngularForms.FrameJet
