import Ricci5.KummerPeriodRate

/-! The first jets of the scalar coefficients of two tensors and
their first derivatives determine the derivative of their current. -/
noncomputable section
open Manifold Set Filter Matrix
open scoped Manifold Topology ContDiff
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Type*} [TopologicalSpace L] {I : ModelWithCorners ℝ E L}
  {M : Type*} [TopologicalSpace M] [ChartedSpace L M]
  {x : M} {v : TangentSpace I x}

namespace NormalData

structure Along (H : M → NormalData) (v : TangentSpace I x) (i : Fin 4) : Prop where
  val : ∀ j k, Rate v (fun y => (H y).val j k) ((H x).d i j k)
  d : ∀ l j k, Rate v (fun y => (H y).d l j k) ((H x).dd i l j k)

namespace Along
variable {H Z : M → NormalData} {i : Fin 4}

theorem green_rate (a : Along H v i) (b : Along Z v i) (j) :
    Rate v (fun y => (H y).green (Z y) j) ((H x).dGreen (Z x) i j) := by
  exact (Rate.pair_deriv a.val (b.d j)).sub (Rate.pair_deriv (a.d j) b.val)

theorem bianchi_rate (a : Along H v i) (j) :
    Rate v (fun y => (H y).bianchi j) (dBianchi (H x).dd i j) :=
  Rate.sum (fun k => (a.d k k j).sub (a.d j k k).half)

theorem current_rate (a : Along H v i) (b : Along Z v i) (j) :
    Rate v (fun y => (H y).current (Z y) j) ((H x).dCurrent (Z x) i j) := by
  exact (a.green_rate b j).add ((Rate.sum fun k => (b.val j k).mul (a.bianchi_rate k)).scale 2)

end Along
end NormalData

end Ricci5.PeriodMoments.PeriodForm
