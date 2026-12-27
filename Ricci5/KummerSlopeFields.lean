import Ricci5.KummerJetSlope
import Ricci5.KummerDriftBound
import Ricci5.KummerReadContinuous

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Difference quotients in normalized charts. A prospective derivative
is given only by its local coefficient rows, without a global operator
or a hypothesis that those rows descend to the surface. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

set_option synthInstance.maxSize 4096
local instance coeffJet1 : NormedAddCommGroup FullJet := inferInstance
local instance coeffJet2 : NormedSpace ℝ FullJet := inferInstance
local instance coeffJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance coeffJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

abbrev JetRows := Resolved → I → E → FullJet →L[ℝ] ℝ

def jetSlopeError (m n : ChartMetrics) (c : ℝ) (d : JetRows) : JetRows :=
  fun y j x => c • (roughCLM (m y) 1 j x - roughCLM (n y) 1 j x) - d y j x

def jetAction (P : BackgroundScale) (p : Resolved → SchauderPatch) (ν : ℝ)
    (d : JetRows) (u : OneForm) : PatchRows :=
  fun y x j => d y j x (fullJet ((p y).read P ν u) x)

structure JetSlopeBound (p : Resolved → SchauderPatch) (α s q : ℝ)
    (m n : ChartMetrics) (c : ℝ) (d : JetRows) : Prop where
  nonneg : 0 ≤ q
  left : ∀ y, ∀ x ∈ closedBall (p y).center s, RegularAt (m y) x
  right : ∀ y, ∀ x ∈ closedBall (p y).center s, RegularAt (n y) x
  size : ∀ y j, ∀ x ∈ closedBall (p y).center s, ‖jetSlopeError m n c d y j x‖ ≤ q
  osc : ∀ y j, ∀ x ∈ closedBall (p y).center s, ∀ z ∈ closedBall (p y).center s,
    ‖jetSlopeError m n c d y j x - jetSlopeError m n c d y j z‖ ≤ q * dist x z ^ α

variable {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ s q t a : ℝ} {m : ℝ → ChartMetrics} {d : JetRows}
    {A : ℝ → WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α}

def SlopeBound (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (ν α δ s q : ℝ) (D : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α) (d : JetRows) : Prop :=
  ∀ u y j, Box (closedBall (p y).center s) s α
    (fun x => (p y).read P (ν+2) (TestSource.toForm (D u)) x j -
      jetAction P p ν d (WeightedC2.toForm u) y x j) (4*q*‖u‖)

theorem JetSlopeBound.apply_slope (h : JetSlopeBound p α s q (m a) (m t) (a-t)⁻¹ d)
    (ha : 0 < α) (hb : α < 1) (hs : 0 < s) (lt : s < δ) (le : s ≤ 1)
    (ra : RepresentsDrift P p ν α δ (m a) (A a))
    (rt : RepresentsDrift P p ν α δ (m t) (A t)) :
    SlopeBound P p ν α δ s q (slope A t a) d := by
  intro u y j
  have b := (u.bound.localBound y s lt).rough_slope_box hs le ha hb
    (h.left y) (h.right y) j (a-t)⁻¹ (d y j) h.nonneg (h.size y j) (h.osc y j)
  apply b.of_eqOn
  intro x hx
  have mem := closedBall_subset_ball lt hx
  simp only [slope_def_module,smul_apply,sub_apply,
    map_smul,map_sub,SchauderPatch.read_smul,SchauderPatch.read_sub,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,ra u y x mem,rt u y x mem,driftRows,sub_sub_sub_cancel_right,jetAction]

end Ricci5.Kummer.RealGeometry
