import Ricci5.KummerPortalLaw

/-! # Magnification of the jet, positivity and the exact source tensor -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Portal

open Kummer Kummer.CanonicalForm Kummer.AxisHeat Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Pencil (Sheet Stroke)
open Canvas (Room sample decode)
open BaseMetric (height lateral)
variable {T S t u r s c l M : ℝ} {z : Y} {x : E} {v w : Stroke} {a : Spin}
    {H K : Sheet C2} {b : Tip} {d : Bool} {p q : C2} {V W R F : J → Field}
    {h : Jet Room}

structure Test (G : Pencil.Input C2) (h : Jet Room) (B : Fibre) : Prop where
  valid : G.Valid h
  eqn : G.source Canvas.frame h = decode B

theorem Law.test (g : Law T K v V W z) (m : H.Sound w.value q)
    (f : Magnify.Matches r s H K w.value q) (d : Magnify.Related r s v w)
    (l : lateral z.2 = r • q) :
    Test (H.input w q) ((sample V z).dilate r) (r^2 • live W z) := by
  have n := g.sound.regular
  rw [l] at n
  constructor
  · apply m.valid ((Canvas.sym g.smooth).dilate r)
    have u := g.pos
    unfold Canvas.definite at u
    rw [l] at u
    rw [f.back d n]
    exact u
  rw [f.source d m.regular n,←l,←g.read]
  apply ContinuousLinearMap.ext; intro i
  apply ContinuousLinearMap.ext; intro a
  rw [smul_apply,smul_apply,Canvas.decode_apply,Canvas.decode_apply]
  simp only [smul_eq_mul,ProductAtlas.value,ProductAtlas.sq,Spatial.form,Residual.bundle_apply,
    Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.smul_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j hj
  rw [mul_left_comm,Finset.mul_sum]
  apply congrArg
  apply Finset.sum_congr rfl; intro k hk
  ring

end Ricci5.Portal
