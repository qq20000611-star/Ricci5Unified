import Ricci5.KummerCutPathResidual
import Ricci5.KummerUnitDefect

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! All three components and the scalar curvature for the actual cut family, in physical chart coordinates. The four-dimensional Ricci and trace terms have not been discarded. -/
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
set_option maxHeartbeats 3200000
variable {φ : CoordinateSpace 2 → CoordinateSpace 16} {z : CoordinateSpace 2}
open LocalMetric.OrthogonalSlice (lieMetric fibreRicci)

def CutDefectLaw (m : ℝ) (L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ)
    (φ : CoordinateSpace 2 → CoordinateSpace 16) (z : CoordinateSpace 2)
    (y : Resolved) (x : E) : Prop :=
  let q := insertSlice (z 0) x
  let M := cutSliceMetric m P p y
  let V := cutSliceFields m L y
  let G := cutAmbient m L φ y (z 1)
  let D := defect G (physicalRate M V φ z x) (cutTimeGauge m L φ y (z 1)) q
  let K := modes M V
  let T := pathTensor K φ z 0
  let τ := fun r => trace (raised G r)
  RegularAt G q ∧ depth G q = 1 ∧
  (∑ j, against (G q) D j * normal (G q) j) = -advance G τ q - sizeSq G q/2 ∧
  (∀ j : I, against (G q) D j.succ =
    (∑ i, M (φ z) x i j * mixedFirst V φ z x i) -
    (∑ i, fibreRicci (M (φ z)) x i j * cutLift m L φ z 0 y x i) -
    partialDeriv (fibreTrace (M (φ z)) T) j x / 2) ∧
  (∀ i j : I, D i.succ j.succ = (∑ A, K A (φ z) x i j * heat φ z A) +
    axialQuadratic V K φ z x (M (φ z) x)⁻¹ i j + 2 * fibreRicci (M (φ z)) x i j -
    τ q/2 * T x i j) ∧
  scalar G q = verticalScalar (M (φ z)) x - advance G τ q - sizeSq G q/4 - τ q^2/4

theorem CutResponse.defect_law (s : CutResponse hm ρ C L) (ha : 0 < α) (hb : α < 1)
    (hu : tipParameter (φ z) ∈ ball (0:Tip → ℝ) ρ)
    (reg : ContDiffAt ℝ 3 φ z) (hx : x ∈ ball (p y).center δ) :
    CutDefectLaw m L φ z y x := by
  have f := s.slice ha hb hu reg hx
  obtain ⟨n,b,t⟩ := f.unit_defect
  refine ⟨f.ambient.1,f.ambient.2.self_of_nhds,n,?_,t,f.unit_scalar⟩
  intro j
  have e := b j
  rw [s.path_residual ha hb hu reg hx 0 j,cut_lift_eq m L (reg.differentiableAt (by norm_num)) 0 hx,
    ← sub_eq_add_neg] at e
  exact e

theorem cut_defect {m ν α : ℝ} (hm : 0 < m) (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ r δ ρ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < ρ ∧ 0 < C ∧
      ∀ R ∈ Ioo (0:ℝ) r, ∃ P : BackgroundScale, P.a = R^8 ∧ P.S = R^2 ∧
      ∃ (p : Resolved → SchauderPatch)
        (L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ),
      CutResponse hm ρ C L ∧
      ∀ (φ : CoordinateSpace 2 → CoordinateSpace 16) z,
        tipParameter (φ z) ∈ ball (0:Tip → ℝ) ρ → ContDiffAt ℝ 3 φ z →
        ∀ y, ∀ x ∈ ball (p y).center δ, CutDefectLaw m L φ z y x := by
  obtain ⟨r,d,b,c,hr,hd,hb',hc,get⟩ := cut_response hm lo hi ha hb
  refine ⟨r,d,b,c,hr,hd,hb',hc,?_⟩
  intro R hit
  obtain ⟨P,a,S,p,L,sol⟩ := get R hit
  exact ⟨P,a,S,p,L,sol,fun _ _ hu hφ _ _ hx => sol.defect_law ha hb hu hφ hx⟩

end Ricci5.Kummer.RealGeometry
