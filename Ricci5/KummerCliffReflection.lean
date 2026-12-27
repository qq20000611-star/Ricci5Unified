import Ricci5.KummerCliffCoefficients
import Ricci5.KummerCapReadReflect
import Ricci5.KummerProductAtlasParity

/-! # The fifteen physical components under reflection in a fixed cap -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open BaseMetric (placed tangent height lateral Good)
open Canvas (Room frame decode sample point plate)
open AxialFamily (patch fits)
open HeatGauge (eu)
open AtlasHeat Parametrix
open Nonlinear (Solution)
open Epoch (stop region perturb law chart)
variable [FlatShape] {L : Kummer.Main.Setup} {l t : ℝ} {A : Site} {z : Y} {x : Space5}
open EguchiHanson LocalMetric AdaptedGeometry
open Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open BoltFrame (encode)
variable {s₀ : Solution L l} {p q : C2} {r : ℝ} {v : Spin} {i j : Fin 4}

def flip : G := Multiplicative.ofAdd (0,1)

omit [FlatShape] in
theorem reverse (r : ℝ) : angle flip r = -r := by simp [angle,flip]

theorem reflect_slots (s₀ : Solution L l) (m : p ∈ affineDomain)
    (h : r ∈ (arc_at 0).choose.map.target) (n : -r ∈ (arc_at 0).choose.map.target) (t : ℝ) :
    live (perturb s₀ tip) (t,flat (p,r)) =
    sign flip (live (perturb s₀ tip) (t,flat (p,-r))) := by
  have a : tip.moved flip = CapRead.site 0 false (moveArc flip (arc_at 0).choose) := by
    change CapRead.site ((0:Tip)+0) false _ = _
    rw [zero_add]
    rfl
  have e := take_action (a:=tip) (z:=(t+stop L,flat (p,r))) s₀.U flip
    (CapRead.place 0 false m h)
  rw [Pond.symm s₀.bound,a,turn_flat,reverse] at e
  have g := CapRead.target flip h
  rw [reverse] at g
  have l : lateral (flat (p,-r)) ∈ affineDomain := by simpa only [lateral,flat.symm_apply_apply]
  have u : height (flat (p,-r)) = -r := by rw [height,flat.symm_apply_apply]
  rw [← CapLens.agree l (u.symm ▸ g),
    CapLens.agree (a:=(arc_at 0).choose) l (by rwa [u])] at e
  exact e

theorem tangent_slot (s₀ : Solution L l) (m : p ∈ affineDomain)
    (h : r ∈ (arc_at 0).choose.map.target) (n : -r ∈ (arc_at 0).choose.map.target)
    (t : ℝ) (i j : Fin 4) :
    perturb s₀ tip (key i.succ j.succ) (t,flat (p,r)) =
    perturb s₀ tip (key i.succ j.succ) (t,flat (p,-r)) := by
  have g := congrFun (reflect_slots s₀ m h n t) (key i.succ j.succ)
  rw [sign_apply,factor_eq] at g
  have a : odd (key i.succ j.succ) = false := by fin_cases i <;> fin_cases j <;> decide
  simpa [a,flip,live] using g

theorem mixed_slot (s₀ : Solution L l) (m : p ∈ affineDomain) (t : ℝ) (i : Fin 4) :
    perturb s₀ tip (key i.succ 0) (t,flat (p,0)) = 0 := by
  have h := (arc_at 0).choose_spec
  have g := congrFun (reflect_slots s₀ m h (by simpa) t) (key i.succ 0)
  rw [sign_apply,factor_eq] at g
  have a : odd (key i.succ 0) = true := by fin_cases i <;> decide
  simp [a,flip,live] at g
  linarith

theorem phase_reflect (s₀ : Solution L l) (m : (t,0) ∈ region L tip) (p : C2) (r : ℝ) :
    (Epoch.line s₀ (t,flat (p,-r))).value = (Epoch.line s₀ (t,flat (p,r))).value := by
  simp only [Epoch.line,height,flat.symm_apply_apply]
  simpa only [Terminal.sign,one_smul] using! Rhythm.parity s₀.mem (Epoch.active m) r .v

theorem at_zero (s₀ : Solution L l) (m : (t,0) ∈ region L tip) (p : C2) :
    (Epoch.line s₀ (t,flat (p,0))).slope = 0 := by
  simp only [Epoch.line,height,flat.symm_apply_apply]
  apply neg_eq_self.mp
  simpa only [Terminal.sign,neg_zero,neg_one_smul] using! Rhythm.parity s₀.mem (Epoch.active m) 0 .z

end Ricci5.Cliff
