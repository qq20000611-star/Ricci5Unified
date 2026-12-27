import Ricci5.KummerWeldState

/-! # Transport of the inverse metric and traced connection -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Weld

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback up Shift Change Dual christ)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Stroke Input Positive)

open Canvas (Room frame decode encode sample point sectionAt plate output)
open AxialFamily (patch fits)
variable [FlatShape] {A : Site} {t o T α s r : ℝ} {b : Spin} {H K : Pencil.Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {j : J}

open Kummer.Main
open Nonlinear (Solution)
open Outside (duration duration_pos)
open Panel (Stage)
variable {L : Kummer.Main.Setup} {l : ℝ} {P : FiveManifold} {i : Ix}

open Epoch (stop region line perturb law chart)
open Balance (co components traceConn)
open Channel (Law)
variable {B : Site} {C : Change Room} {D₀ D₁ : Law} {y₀ : Y}

open HeatJet (Row Square)
namespace State
variable {G N : State} {a b₀ : Law} {w : Y} {c : Change Room}

def jac (c : Change Room) : HeatJet.Square := fun i j => frame.l i (c.J (frame.e j))

omit [FlatShape] in
theorem row (c : Change Room) (i : Ix) :
    Balance.dualize frame (jac c i) = (frame.l i).comp c.J.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  change _ = frame.l i (c.J x)
  conv_rhs => rw [←frame.expand x]
  simp only [Balance.dualize,jac,sum_apply,smul_apply,map_sum,map_smul,smul_eq_mul,mul_comm]

variable (h : G.Carries N c) (u : G.Reads a z) (v : N.Reads b₀ w)
include h u v

omit [FlatShape] in
theorem symbol : co frame N.B = Bochner.raise (jac c) (co frame G.B) := by
  funext i j
  have d := h.actual.inverse v.actual u.actual ((frame.l j).comp c.J.toContinuousLinearMap)
  have p : c.covector ((frame.l j).comp c.J.toContinuousLinearMap) = frame.l j := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := c.J.surjective x
    rw [c.covector_apply]
    rfl
  rw [p] at d
  rw [Bochner.raise,Balance.form_co,Balance.raised,row,row]
  exact congrArg (frame.l i) d.symm

omit [FlatShape] in
theorem connection :
    c.J (traceConn frame G.B G.f G.D) = traceConn frame N.B N.f N.D + frame.trace G.B c.K := by
  unfold traceConn
  rw [frame.independent (c.moved frame) N.B]
  simp only [Residual.Frame.trace,map_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.reference.christoffel v.background u.background,
    h.actual.inverse v.actual u.actual]
  rfl

omit [FlatShape] in
theorem speed_eq : c.J G.speed + frame.trace G.B c.K = N.speed := by
  rw [speed,speed,map_sub,h.field,connection h u v]
  abel

end State

end Ricci5.Weld
