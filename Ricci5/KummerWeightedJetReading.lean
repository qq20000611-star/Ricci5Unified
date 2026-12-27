import Ricci5.KummerJetActionLinear
import Ricci5.KummerMixedGain

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The actual weighted solution space supplies continuous second
jet readings on the whole open chart. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Spatial
set_option synthInstance.maxSize 8192
local instance wjr1 : NormedAddCommGroup FullJet := inferInstance
local instance wjr2 : NormedSpace ℝ FullJet := inferInstance

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ : ℝ}

def weightedRead (y : Resolved) (w : WeightedC2 P p ν α δ) :=
  (p y).read P ν (WeightedC2.toForm w)

set_option maxHeartbeats 1600000 in
theorem weighted_jet_reading (hd : 0 < δ) (y : Resolved) :
    JetReading (weightedRead (P:=P) (p:=p) (ν:=ν) (α:=α) (δ:=δ) y) (p y).center δ α := by
  refine ⟨fun w => w.bound.localBound y _ (half_lt_self hd),?_⟩
  intro x hx
  let R : WeightedC2 P p ν α δ →ₗ[ℝ] (E → E) :=
    (patchReadLinear P (p y) ν).comp WeightedC2.toForm
  have sm (w : WeightedC2 P p ν α δ) : ContDiffAt ℝ 2 (R w) x := w.patch_regular y hx
  let L : WeightedC2 P p ν α δ →ₗ[ℝ] FullJet := {
    toFun w := fullJet (R w) x
    map_add' v w := by rw [map_add R, fullJet_add_at (sm v) (sm w)]
    map_smul' c w := by rw [map_smul R, fullJet_smul_at, RingHom.id_apply] }
  have bound (w : WeightedC2 P p ν α δ) : ‖L w‖ ≤ 1 * ‖w‖ := by
    have b := w.bound.localBound y _ (mem_ball.mp hx)
    have hit : x ∈ closedBall (p y).center (dist x (p y).center) := mem_closedBall.mpr le_rfl
    rw [one_mul]
    exact max_le (b.value x hit) (max_le (b.grad x hit) (b.second x hit))
  exact ⟨L.mkContinuous 1 bound,fun _ => rfl⟩

set_option maxHeartbeats 1600000 in
theorem weighted_mixed_eval {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w : X → WeightedC2 P p ν α δ} {u : X} {y : Resolved} {s A : ℝ} {k n : ℕ}
    (hd : 0 < δ) (hs : s < δ) (hw : ContDiffAt ℝ (⊤ : ℕ∞) w u)
    (ctrl : Mixed (closedBall (p y).center s) α k u n (jetFamily (weightedRead y) w) A)
    (d : Fin n → X) (unit : ∀ i, ‖d i‖ ≤ 1) :
    Control (closedBall (p y).center s) α k
      (fullJet (weightedRead y (iteratedFDeriv ℝ n w u d))) A := by
  apply (ctrl.eval d unit).congr
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hs hx)] with z hz
  obtain ⟨L,eq⟩ := (weighted_jet_reading (P:=P) (ν:=ν) (α:=α) hd y).linear z hz
  have e : jetFamily (weightedRead y) w z = L ∘ w := funext fun t => eq (w t)
  rw [e,L.iteratedFDeriv_comp_left hw (by simp),eq]
  rfl

end Ricci5.Kummer.RealGeometry
