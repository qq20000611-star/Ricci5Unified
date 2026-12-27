import Ricci5.KummerResponseRegular
import Ricci5.ShiftedSliceFamily

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Assemble the physically rescaled fibre and the two shifts. The
sixteen entries are indexed by the two-torsion points of the torus. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight
local notation "∞" => (⊤ : ℕ∞)
variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ m ρ C : ℝ}
    {hm : 0 < m} {L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ}
    {u : Tip → ℝ} {y : Resolved} {x : E}
open LocalMetric
set_option synthInstance.maxSize 8192

def tipIndex : Tip ≃ Fin 16 := Fintype.equivFinOfCardEq card_tip

def tipParameter (v : CoordinateSpace 16) (i : Tip) := v (tipIndex i)

theorem tipParameter_smooth : ContDiff ℝ ∞ tipParameter :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ (tipIndex i)

def cutSliceMetric (m : ℝ) (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (y : Resolved) : MetricFamily 4 16 := fun v q =>
  (p y).scale P ^ 2 • additiveCharts m P p (tipParameter v) y q

def cutSliceFields (m : ℝ) (L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ)
    (y : Resolved) : GaugeFamily 4 16 := fun A v =>
  additiveShift m (tipParameter v) (L (tipParameter v) (Pi.single (tipIndex.symm A) 1)) y

variable {φ : CoordinateSpace 2 → CoordinateSpace 16} {z : CoordinateSpace 2}

set_option maxHeartbeats 3000000 in
theorem CutResponse.slice (s : CutResponse hm ρ C L) (ha : 0 < α) (hb : α < 1)
    (hu : tipParameter (φ z) ∈ ball (0:Tip → ℝ) ρ)
    (reg : ContDiffAt ℝ 3 φ z) (hx : x ∈ ball (p y).center δ) :
    FamilyRegular (cutSliceMetric m P p y) (cutSliceFields m L y) φ z x := by
  let R : CoordinateSpace 16 × E → (Tip → ℝ) × E := fun v => (tipParameter v.1,v.2)
  have r : ContDiffAt ℝ 2 R (φ z,x) :=
    (((tipParameter_smooth.of_le (by simp : 2 ≤ (∞ : WithTop ℕ∞))).contDiffAt.comp
      (φ z,x) contDiffAt_fst).prodMk contDiffAt_snd)
  refine ⟨?_,?_,?_,contDiffAt_pi.mp reg⟩
  · have nb := r.continuousAt.eventually ((isOpen_ball.prod isOpen_ball).mem_nhds
      (show R (φ z,x) ∈ (ball (0:Tip → ℝ) ρ) ×ˢ ball (p y).center δ from ⟨hu,hx⟩))
    filter_upwards [nb] with v hv
    exact (s.positive (u:=tipParameter v.1) (x:=v.2) (y:=y) hv.1 hv.2).smul
      (pow_pos (s.valid y).scale_pos 2)
  · intro i j
    exact contDiffAt_const.mul (((s.metric hu hx i j).of_le (by simp)).comp (f:=R) (φ z,x) r)
  · intro A i
    exact (s.vector ha hb hu hx (Pi.single (tipIndex.symm A) 1) i).comp (f:=R) (φ z,x) r

end Ricci5.Kummer.RealGeometry
