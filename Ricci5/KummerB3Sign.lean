import Ricci5.KummerB3Stretch
import Ricci5.KummerB3PeriodRate

/-!
# A nonzero sign and normalization check for B3

This is the constant-form sector with volume one. The strain is
diag(1,1,-1,-1). The graph uses u = Q(k,p), hence the sign below. -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator
open Graph
namespace TwoForms.Example

def u (t : ℝ) := (periods ⊥ L e k (curve.G t)).coord 0 0

theorem zero : u 0 = 0 := by
  rw [u,curve.center,basis.unique (Density.one L) elliptic_one base]
  rfl

theorem period_sign : HasDerivAt u (-1) 0 := by
  have h := basis.derivative base (curve.compatible star_eq) curve.center
    curve.dG.self_of_nhds.hasFDerivAt 0 0
  apply h.hasDerivAt.congr_deriv
  change probeAt (e 0) (k 0) (deriv curve.G 0) = -1
  rw [probeAt_apply,rate,real_inner_smul_left,(independent 0 0).2.1]
  norm_num

end TwoForms.Example
end Ricci5.Kummer.Projection.Tensor

