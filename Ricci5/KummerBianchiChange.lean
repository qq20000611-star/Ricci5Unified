import Ricci5.KummerPatchNabla
import Ricci5.KummerPatchGrad
import Ricci5.KummerFrameTrace
import Ricci5.FibreTraceDerivative

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The fibre Bianchi operator is natural under a nonlinear metric
change. The divergence contracts the first and third slots of the
covariant derivative. No symmetry assumption on the tensor is used. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder.Change
open LocalMetric.ShiftedSlice

variable {g h T U : MetricField} {x : E} {F : E → E}

theorem fibreTrace_change (c : MetricChangeAt g h F x)
    (e : T =ᶠ[𝓝 x] fun y => (jac F y)ᵀ * U (F y) * jac F y) :
    fibreTrace g T =ᶠ[𝓝 x] fun y => fibreTrace h U (F y) := by
  filter_upwards [c.near,e] with y cy hy
  rw [fibreTrace, fibreTrace, cy.metric.self_of_nhds, hy, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ (jac F y), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Frame.inverse cy.jac_unit]

theorem fibreDiv_change (c : MetricChangeAt g h F x) (hd : EntryDiff U (F x))
    (e : T =ᶠ[𝓝 x] fun y => (jac F y)ᵀ * U (F y) * jac F y) (j : I) :
    fibreDiv g T x j = Frame.one (jac F x) (fibreDiv h U (F x)) j := by
  have perm (i k : I) :
      Frame.three (jac F x) (nablaTensor h U (F x)) i j k =
      Frame.three (jac F x) (fun a b d => nablaTensor h U (F x) a d b) i k j := by
    rw [Frame.rotate₃, Frame.swap₁₂]
  rw [div_germ (g:=g) EventuallyEq.rfl e, fibreDiv, c.metric.self_of_nhds]
  simp only [nabla c hd, perm]
  exact Frame.contract_three c.jac_unit (h (F x)) (fun a b d => nablaTensor h U (F x) a d b) j

theorem bianchi_change (c : MetricChangeAt g h F x) (hd : EntryDiff U (F x))
    (e : T =ᶠ[𝓝 x] fun y => (jac F y)ᵀ * U (F y) * jac F y) :
    LocalMetric.ShiftedSlice.bianchi g T x = pullForm F (LocalMetric.ShiftedSlice.bianchi h U) x := by
  funext j
  change bianchi g T x j = Frame.one (jac F x) (bianchi h U (F x)) j
  rw [bianchi, fibreDiv_change c hd e, LocalMetric.partial_germ_eq (fibreTrace_change c e),
    partial_comp (trace_diff c.target hd) (c.smooth.differentiableAt (by norm_num))]
  simp only [Frame.one, bianchi, mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div]

end Ricci5.Kummer.Schauder.SecondOrder.Change
