import Ricci5.KummerCoveringFrozenCost
import Ricci5.KummerCoveringUnitBound
import Ricci5.KummerMeridianPoint

/-! # Reading the frozen transverse Laplacian on the resolved plane -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm
open Kummer.Residual
open Canvas (Room frame)
open ALE (Spin)
open Pencil (Sheet Stroke Input data)
open CovariantScalar (lap hess0)
variable {ξ : Spin} {H : Sheet C2} {x : C2} {p : Room}
    {F : Spin × C2 → ℝ} {g : C2 → Form C2} {B : C2 → Sharp C2} {f : C2 → ℝ}

open BoltFrame (encode)
open EguchiHanson (Space4)
open Spatial (standard)

theorem plane_lap (r : ∀ x, Regular g B x) (m : ContDiff ℝ 2 f)
    (H : Space4 → Form Space4) (D : Space4 → Sharp Space4) (z : Space4)
    (u : Regular H D z)
    (j : Relabel.Carries encode.symm (spatial g (encode.symm z)) (spatial H z)) :
    lap (standard 4) H D (f ∘ encode.symm) z =
      lap (Relabel.moved encode.symm (standard 4)) g B f (encode.symm z) := by
  let a := standard 4
  let E := encode.symm
  have c := (r (encode.symm z)).metric
  have b (i : Fin 4) :
      E (D z (a.l i)) = B (E z) ((Relabel.moved E a).l i) := by
    apply Relabel.inverse j c u.metric
    intro t
    change a.l i t = a.l i (E.symm (E t))
    rw [E.symm_apply_apply]
  have p (v w : Space4) :
      hess0 H D (f ∘ E.toContinuousLinearMap) z v w = hess0 g B f (E z) (E v) (E w) := by
    have e : E (lc H D z v w) = lc g B (E z) (E v) (E w) :=
      Relabel.connection j c u.metric v w
    rw [hess0,hess0,CovariantScalar.restrict _ m,
      fderiv_comp _ (m.differentiable (by norm_num) _) E.toContinuousLinearMap.differentiableAt,
      E.toContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply]
    exact congrArg (fun y => _ - (fderiv ℝ f (E z)) y) e
  apply Finset.sum_congr rfl
  intro i _
  exact (p (a.e i) (D z (a.l i))).trans
    (congrArg (hess0 g B f (E z) (E (a.e i))) (b i))

theorem price_lap (a : Frame C2 (Fin 4)) (H : Sheet C2) (ξ : Spin)
    (r : ∀ x, Regular (fun y => H.metric (ξ,y)) B x)
    (F : Spin × C2 → ℝ) (m : ContDiff ℝ 2 (fun y => F (ξ,y))) (x : C2) :
    price H F (frozen ξ) x 0 =
      -lap a (fun y => H.metric (ξ,y)) B (fun y => F (ξ,y)) x := by
  have k := CovariantScalar.product r ((0,x) : Room)
  rw [←frozen_base H ξ x] at k
  rw [frozen_cost H F ξ x _ k,CovariantScalar.independent frame a.axial,
    CovariantScalar.product_lap r a _ m]

end Ricci5.Covering
