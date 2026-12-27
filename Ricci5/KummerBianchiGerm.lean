import Ricci5.ShiftedSliceBianchi
import Ricci5.MetricScaling
import Ricci5.KummerSchauderEquation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The Bianchi operator depends only on the metric germ and the
variation germ. A spatially constant factor commutes with both the
covariant divergence and the derivative of the metric trace. -/
noncomputable section
open Filter Topology Matrix
namespace Ricci5.Kummer.RealGeometry
open Schauder LocalMetric LocalMetric.ShiftedSlice

theorem bianchi_scale_germ {g h T U : SecondOrder.MetricField} {x : E} {c : ℝ}
    (eg : g =ᶠ[𝓝 x] h) (et : T =ᶠ[𝓝 x] fun y => c • U y) :
    bianchi g T x = c • bianchi h U x := by
  have tr : fibreTrace g T =ᶠ[𝓝 x] fun y => c * fibreTrace h U y := by
    filter_upwards [eg,et] with y e t
    rw [fibreTrace,e,t,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
    rfl
  have nab (i j k : I) : nablaTensor h (fun y => c • U y) x i j k =
      c * nablaTensor h U x i j k := by
    simp only [nablaTensor,Matrix.smul_apply,smul_eq_mul,partial_scale,mul_sub,Finset.mul_sum]
    simp only [mul_left_comm c]
  funext j
  rw [Pi.smul_apply,smul_eq_mul,bianchi,bianchi,div_germ eg et j,partial_germ_eq tr,partial_scale,
    mul_sub,mul_div_assoc]
  simp only [fibreDiv,nab,Finset.mul_sum,mul_left_comm c]

end Ricci5.Kummer.RealGeometry
