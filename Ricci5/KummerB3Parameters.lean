import Ricci5.KummerB3Frechet
import Ricci5.KummerB3Fibre

/-! # Marked graph germs and the full continuous linear differential -/
noncomputable section
open Set Filter Topology Matrix MeasureTheory
namespace Ricci5.Kummer.Projection.Tensor
open Graph Ricci5.PeriodMoments.Harmonic
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {m : Marking μ H ι κ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {p : E → Matrix ι κ ℝ}

/-- A marked family in a neighbourhood of the observation. The only
Fréchet differentiability assumed is that of the two-form density operator. -/
structure Family (m : Marking μ H ι κ) (p : E → Matrix ι κ ℝ) (x : E) where
  G : E → End H
  A : E → ι → H
  B : E → κ → H
  center : G x = 1
  plus : A x = m.A
  minus : B x = m.B
  smooth : DifferentiableAt ℝ G x
  graph : ∀ᶠ y in 𝓝 x, Graph.Frame (m.F.exacts m.D) m.e m.k (G y) (p y) (A y) (B y)

namespace Family
variable (q : Family m p x) (i : ι) (β : κ → ℝ)
def differential : E →L[ℝ] ℝ :=
  ∑ j, β j • (probeAt (m.A i) (m.B j)).comp (fderiv ℝ q.G x)

theorem frechet : HasFDerivAt (fun y => component i β (p y)) (q.differential i β) x := by
  have c := q.smooth.continuousAt.sub (continuousAt_const (y := (1 : End H)))
  have t : ∀ᶠ y in 𝓝 x, ‖q.G y-1‖ < 1/2 :=
    (c.norm (gt_mem_nhds (show ‖q.G x-1‖ < 1/2 by rw [q.center,sub_self,norm_zero]; norm_num)))
  have e : ∀ᶠ y in 𝓝 x, Elliptic (q.G y) := t.mono fun _ h => elliptic_near h
  have d := graph_fderiv q.graph e q.smooth.hasFDerivAt
  rw [differential,← q.plus,← q.minus]
  exact HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (d i j).const_mul (β j)

theorem apply (r : PeriodPath m) (v : E) (h : fderiv ℝ q.G x v = deriv r.G 0) :
    q.differential i β v = component i β (m.variation (r.U 0)) := by
  simp only [differential,_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,h,probeAt_apply,r.trace_cancel,component,Marking.variation,of_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end Family
end Ricci5.Kummer.Projection.Tensor
