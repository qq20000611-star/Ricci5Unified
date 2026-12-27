import Ricci5.KummerCoveringFrozenShift

/-! # The stationary price on a product equals minus its scalar Laplacian -/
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

theorem still_cost (g : Room → Form Room) (B : Room → Sharp Room) (f : Room → ℝ) (p : Room) :
    (0 : ℝ) - frame.trace (B p) (fderiv ℝ (fderiv ℝ f) p) -
      fderiv ℝ f p (0 - Balance.traceConn frame (B p) (spatial g p) (B p)) =
        -lap frame g B f p := by
  simp only [lap,hess0,lc,Balance.traceConn,Frame.trace,Finset.sum_sub_distrib,
    zero_sub,map_neg,map_sum]
  rw [neg_sub_neg,neg_sub]
  rfl

theorem frozen_base (H : Sheet C2) (ξ : Spin) (x : C2) :
    H.back (frozen ξ) x = spatial (Relabel.cylinder (fun y => H.metric (ξ,y))) (0,x) := by
  rw [Pencil.Sheet.back,Pencil.Sheet.ambient,frozen_value]
  rfl

theorem frozen_cost (H : Sheet C2) (F : Spin × C2 → ℝ) (ξ : Spin) (x : C2)
    (D : Room → Sharp Room) (k : (H.back (frozen ξ) x).Metric (D (0,x))) :
    price H F (frozen ξ) x 0 = -lap frame (Relabel.cylinder (fun y => H.metric (ξ,y)))
      D ((fun y => F (ξ,y)) ∘ v) (0,x) := by
  have i : (H.back (frozen ξ) x).val.inverse = D (0,x) := by
    apply ContinuousLinearMap.ext
    intro m
    exact ((Pencil.Positive.dual k.positive).1 (D (0,x) m) |>.symm.trans
      (congrArg (H.back (frozen ξ) x).val.inverse (k.right m))).symm
  rw [frozen_base] at i
  have z : Pencil.ticks F (frozen ξ) x = 0 :=
    map_zero (fderiv ℝ F (ξ,x))
  have r : ((0 : Form Room), (0 : Tri Room ℝ), (0 : Quad Room ℝ)) = (0 : Jet Room) := rfl
  simp only [price,cost,Weld.State.speed,Weld.realize,Input.shift,Input.inv,Input.motion,
    Input.base,Input.ref,Pencil.Sheet.input,r,add_zero,frozen_shift,unshift,unshift_inv,
    frozen_static,map_zero,i,frozen_base,Pencil.data,Pencil.first,Pencil.second,z,frozen_value]
  exact still_cost _ D _ _

end Ricci5.Covering
