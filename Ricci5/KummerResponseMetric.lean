import Ricci5.KummerCutResponse
import Ricci5.KummerAdditiveChartDecay

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Joint regularity in the marked areas and the chart coordinate,
and the actual metric rate along a multidimensional path. -/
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

theorem CutResponse.positive (s : CutResponse hm ρ C L) (hu : u ∈ ball (0:Tip → ℝ) ρ)
    (hx : x ∈ ball (p y).center δ) : (additiveCharts m P p u y x).PosDef := by
  have rg : LocalMetric.RegularAt (additiveCharts m P p u y) x :=
    regular_smul (areaPath_regular_at s.small s.valid s.size (s.hits u hu (tipAt y)) y x hx)
      (additiveFactor_pos hm P u)
  exact rg.positive.self_of_nhds

theorem CutResponse.metric (s : CutResponse hm ρ C L) (hu : u ∈ ball (0:Tip → ℝ) ρ)
    (hx : x ∈ ball (p y).center δ) (i j : I) :
    ContDiffAt ℝ ∞ (fun z : (Tip → ℝ) × E => additiveCharts m P p z.1 y z.2 i j) (u,x) := by
  have b := area_error_smoothAt s.small (s.valid y) s.size (s.hits u hu (tipAt y)) hx i j
  have a : ContDiffAt ℝ ∞ (areaEntry P (p y) i j) (additiveScales m P u (tipAt y),x) := by
    simpa only [areaEntryError,sub_add_cancel] using
      (b.add (contDiffAt_const (c:=(1:Square) i j)))
  have sc : ContDiffAt ℝ ∞ (fun z : (Tip → ℝ) × E => additiveScales m P z.1 (tipAt y)) (u,x) :=
    (contDiffAt_apply ℝ ℝ (tipAt y) (additiveScales m P u)).comp (f:=fun z : (Tip → ℝ) × E => additiveScales m P z.1) (u,x)
      ((s.scales.contDiffAt (isOpen_ball.mem_nhds hu)).comp (u,x) contDiffAt_fst)
  exact ((s.factor.contDiffAt (isOpen_ball.mem_nhds hu)).comp (u,x) contDiffAt_fst).mul
    (a.comp (u,x) (sc.prodMk contDiffAt_snd))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → Tip → ℝ} {z : X}

def pathMetricRate (m : ℝ) (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (φ : X → Tip → ℝ) (z d : X) (y : Resolved) (x : E) : Square :=
  fun i j => fderiv ℝ (fun v => additiveCharts m P p (φ v) y x i j) z d

theorem CutResponse.metric_rate (s : CutResponse hm ρ C L)
    (hu : φ z ∈ ball (0:Tip → ℝ) ρ) (reg : DifferentiableAt ℝ φ z) (d : X)
    (hx : x ∈ ball (p y).center δ) :
    pathMetricRate m P p φ z d y x = tipMetricRate P p (additiveFactor m P)
      (additiveScales m P) (φ z) (fderiv ℝ φ z d) y x := by
  ext i j
  have e : DifferentiableAt ℝ (additiveChartEntry m P p y i j x) (φ z) :=
    ((s.metric hu hx i j).comp (φ z) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by simp)
  exact DFunLike.congr_fun (fderiv_comp z e reg) d

end Ricci5.Kummer.RealGeometry
