import Ricci5.KummerWeldTransform

/-! # First and second derivatives of an atlas change in the moving frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Weld

open Kummer Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp Frame up Shift Change Dual christ)
open Canvas (Room frame)
open Channel (Law)
open AtlasHeat Parametrix
open HeatJet (Row)
variable {T α : ℝ} {G N : State} {a b : Law} {z w : Y} {c : Change Room}
    {φ ψ : Ix → Field} {i j : Ix}

structure Matches (T : ℝ) (φ : Ix → Field) (z : Y) (c : Change Room) : Prop where
  clock : ∀ i, rate T (φ i) z = 0
  first : Bochner.jacobian φ z = State.jac c
  second : ∀ i j k, ds j (ds k (φ i)) z = frame.l i (c.K (frame.e j) (frame.e k))

namespace Matches
variable (h : Matches T φ z c) (u : G.Reads a z)
include h u

theorem advect (i : Ix) :
    Compensate.advect a.b (φ i) z = frame.l i (c.J G.speed) := by
  conv_rhs => rw [←frame.expand G.speed]
  have p (j : Ix) := congrFun u.vector j
  have t (j : Ix) : ds j (φ i) z = frame.l i (c.J (frame.e j)) :=
    congrFun (congrFun h.first i) j
  simp only [Compensate.advect,map_sum,map_smul,smul_eq_mul,t,p,Balance.components]

theorem principal (i : Ix) :
    (Bochner.chartOp a.m).principal T (φ i) z = -frame.l i (frame.trace G.B c.K) := by
  have p (j k : Ix) : a.m j k z = frame.l k (G.B (frame.l j)) :=
    (congrFun (congrFun u.matrix j) k).trans (u.actual.dual _ _)
  simp only [Coeff.principal,Bochner.chartOp,h.clock,zero_sub,p,h.second,
    Residual.Frame.trace,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  conv_rhs => rw [←frame.expand (G.B _)]
  simp only [map_sum,map_smul,smul_eq_mul]

end Matches

end Ricci5.Weld
