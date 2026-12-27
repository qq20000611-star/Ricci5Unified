import Ricci5.KummerReadingRegular
import Ricci5.KummerResponseEquation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Joint C² regularity of the response field in all marked areas
and all spatial coordinates on the normalized chart. -/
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
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000 in
theorem CutResponse.covector (s : CutResponse hm ρ C L) (ha : 0 < α) (hb : α < 1)
    (hu : u ∈ ball (0:Tip → ℝ) ρ) (hx : x ∈ ball (p y).center δ) (h : Tip → ℝ) :
    ContDiffAt ℝ 2 (fun z : (Tip → ℝ) × E => chartGauge (L z.1 h) y z.2) (u,x) := by
  obtain ⟨A,sm,eq⟩ := operator_regular_reading (P:=P) (p:=p) (ν:=ν) s.radius s.size ha hb y
  have op : ContDiffAt ℝ 2 (fun z : (Tip → ℝ) × E => A z.2) (u,x) :=
    (sm.contDiffAt (isOpen_ball.mem_nhds hx)).comp (u,x) contDiffAt_snd
  have vel : ContDiffAt ℝ 2 (fun z : (Tip → ℝ) × E => L z.1 h) (u,x) :=
    (((s.smooth.contDiffAt (isOpen_ball.mem_nhds hu)).of_le (by simp : 2 ≤ (∞ : WithTop ℕ∞))).comp
      (u,x) contDiffAt_fst).clm_apply contDiffAt_const
  have b := (contDiffAt_const (c:=((p y).scale P ^ (ν+1))⁻¹)).smul (op.clm_apply vel)
  apply b.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hx)] with z hz
  exact congrArg (fun v : E => ((p y).scale P ^ (ν+1))⁻¹ • v) (eq z.2 hz (L z.1 h)).symm

set_option maxHeartbeats 3000000 in
theorem CutResponse.vector (s : CutResponse hm ρ C L) (ha : 0 < α) (hb : α < 1)
    (hu : u ∈ ball (0:Tip → ℝ) ρ) (hx : x ∈ ball (p y).center δ) (h : Tip → ℝ) (i : I) :
    ContDiffAt ℝ 2 (fun z : (Tip → ℝ) × E => additiveShift m z.1 (L z.1 h) y z.2 i) (u,x) := by
  have inv := profile_inverse_smooth
    (A:=fun z : (Tip → ℝ) × E => additiveCharts m P p z.1 y z.2)
    (s.metric hu hx) (s.positive hu hx).det_pos.ne'
  have cov := s.covector ha hb hu hx h
  unfold additiveShift raisedOne Matrix.mulVec dotProduct
  apply ContDiffAt.sum
  intro j _
  exact ((inv i j).of_le (by simp)).mul
    (contDiffAt_pi.mp cov j)

end Ricci5.Kummer.RealGeometry
