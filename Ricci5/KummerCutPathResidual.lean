import Ricci5.KummerCutPathTensor

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The physical path tensor has an exact Bianchi residual. No vanishing of fibre Ricci curvature is assumed. -/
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

theorem CutResponse.path_residual (s : CutResponse hm ρ C L) (ha : 0 < α) (hb : α < 1)
    (hu : tipParameter (φ z) ∈ ball (0:Tip → ℝ) ρ)
    (reg : ContDiffAt ℝ 3 φ z) (hx : x ∈ ball (p y).center δ) (a : Fin 2) (j : I) :
    let M := cutSliceMetric m P p y
    let V := cutSliceFields m L y
    bianchi (M (φ z)) (pathTensor (modes M V) φ z a) x j =
      -∑ i, fibreRicci (M (φ z)) x i j * pathLift V φ z a x i := by
  intro M V
  let g := additiveCharts m P p (tipParameter (φ z)) y
  let c := (p y).scale P ^ 2
  have cp : 0 < c := pow_pos (s.valid y).scale_pos 2
  have e : pathTensor (modes M V) φ z a =ᶠ[𝓝 x] fun r => c • cutHorizontal m L φ z a y r :=
    eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ h => s.path_tensor ha hb hu reg h a
  have b := bianchi_germ (M (φ z)) e j
  have f := congrFun (bianchi_homothety g (cutHorizontal m L φ z a y) x cp) j
  have ric (i : I) : fibreRicci (M (φ z)) x i j = fibreRicci g x i j :=
    Finset.sum_congr rfl fun k _ => riemann_scale g cp.ne' x k i k j
  let u := tipParameter (φ z)
  let d := fderiv ℝ (tipParameter ∘ φ) z (Pi.single a 1)
  have sol := (s.unique u hu d (L u d)).mpr rfl
  have dc := (s.factor.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
  have ds := (s.scales.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
  have resid := additive_horizontal_residual hm s.small s.valid s.size (s.hits u hu)
    dc ds sol y x hx j
  have eq : pathLift V φ z a x = cutLift m L φ z a y x :=
    cut_lift_eq m L (reg.differentiableAt (by norm_num)) a hx
  simp only [eq,ric]
  exact (b.trans f).trans resid

theorem CutResponse.path_strain (s : CutResponse hm ρ C L) (ha : 0 < α) (hb : α < 1)
    (hu : tipParameter (φ z) ∈ ball (0:Tip → ℝ) ρ)
    (reg : ContDiffAt ℝ 3 φ z) (hx : x ∈ ball (p y).center δ) :
    let G := cutAmbient m L φ y
    let V := cutTimeGauge m L φ y
    let D := physicalRate (cutSliceMetric m P p y) (cutSliceFields m L y) φ z x
    S (G (z 1)) (insertSlice (z 0) x) = (p y).scale P ^ 2 • cutHorizontal m L φ z 0 y x ∧
    ∀ i j : I, D i.succ j.succ -
      lieMetric (induced (G (z 1)) (z 0)) (OrthogonalSlice.tangential (V (z 1)) (z 0)) x i j =
        (p y).scale P ^ 2 * cutHorizontal m L φ z 1 y x i j := by
  intro G V D
  have f := s.slice ha hb hu reg hx
  refine ⟨f.marked.strain.trans (s.path_tensor ha hb hu reg hx 0),?_⟩
  intro i j
  have eq := f.marked.time (χ:=V (z 1)) (dt:=D) (mem_univ (z 1))
    (uniqueDiffOn_univ _ (mem_univ _)) (f.rate univ)
    (Filter.EventuallyEq.of_eq (in_fibre (cutSliceFields m L y) φ z)) i j
  exact eq.trans (congrArg (fun A : Square => A i j) (s.path_tensor ha hb hu reg hx 1))

end Ricci5.Kummer.RealGeometry
