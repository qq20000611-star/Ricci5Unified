import Ricci5.KummerCoveringScale
import Ricci5.KummerCoveringPrice

/-! # The parabolic weight of the scalar cost -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback up Shift Change Dual christ)
open Canvas (Room frame)
open ALE (Spin)
open Pencil (Sheet Stroke Input data)
open Weld (State)
variable {σ s r t α β : ℝ} {v : Spin} {u w : Stroke}
    {F P : Spin × C2 → ℝ} {H K : Sheet C2}
    {x y : C2} {p q : Room} {h : Jet Room}
    {G N : State} {d e : Balance.Data Room ℝ} {c : Change Room}

open Kummer.Residual (LinearJet christ_scale)
open Magnify (Related Matches)

theorem scaled_coord (b : Shift C2) (g : Jet Room) (r : ℝ) :
    ((b.dilate r).coord (g.dilate r)).d = r • (b.coord g).d := by
  have m (x y : Room) : (b.dilate r).raw.B x y = r • b.raw.B x y := by
    rw [Shift.raw_B,Shift.raw_B,Shift.dilate_d,smul_apply,map_smul,smul_comm]
  apply ContinuousLinearMap.ext; intro x
  apply ContinuousLinearMap.ext; intro y
  apply ContinuousLinearMap.ext; intro z
  simp only [Shift.coord,LinearJet.act_d,m,Shift.raw_A,Shift.dilate_β,
    Jet.dilate_d,Jet.dilate_val,smul_apply,map_smul,smul_add]

theorem speed_scales (a : G.B = N.B) (b : G.D = N.D)
    (c : G.f.d = r • N.f.d) (d : G.v = r • N.v) : G.speed = r • N.speed := by
  simp only [State.speed,Balance.traceConn,Residual.Frame.trace,a,b,c,d,christ_scale,smul_sub,
    Finset.smul_sum]

theorem cost_scales (a : G.B = N.B) (b : G.speed = r • N.speed)
    (h : Scaled r d e) : cost G d = r * cost N e := by
  simp only [cost,Residual.Frame.trace,h.time,h.diff,h.hess,a,b,map_smul,smul_apply,smul_eq_mul,
    mul_sub,Finset.mul_sum]

theorem realize_cost (Q : Input C2) (M : Form Room) (h : Scaled r d e) :
    cost (Weld.realize (Q.dilate r) (M,0,0)) d =
      r * cost (Weld.realize Q (M,0,0)) e := by
  have i : (Q.dilate r).inv (M,0,0) = Q.inv (M,0,0) := by
    rw [Input.inv,Input.inv,Jet.add_val,Jet.add_val]
    rfl
  have y : (Weld.realize (Q.dilate r) (M,0,0)).B =
      (Weld.realize Q (M,0,0)).B := by
    simp only [Weld.realize,i]
    rfl
  refine cost_scales y (speed_scales y rfl (scaled_coord Q.shift Q.base r) ?_) h
  exact map_smul (up (X:=C2)) r Q.motion

theorem scale_price (m : Matches r s H K w.value x) (k : Related r s u w)
    (i : H.Regular w.value x) (j : K.Regular u.value (r • x))
    (a : ContDiffAt ℝ ∞ F (w.value,x)) (b : ContDiffAt ℝ ∞ P (u.value,r • x))
    (e₀ : ∀ᶠ y in 𝓝 (w.value,x), r * F y = P (s • y.1,r • y.2))
    (M : Form Room) :
    price H F w x M = r * price K P u (r • x) M := by
  rw [price,m.input k i j]
  exact realize_cost _ _ (scaled k a b e₀ m.pos)

end Ricci5.Covering
