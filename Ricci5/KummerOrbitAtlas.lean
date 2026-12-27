import Ricci5.KummerOrbitBoxes

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)



open Metric
def boxFrame (x : Resolved) := Classical.choice (surfaceFrame_nonempty x)

theorem finite_margin :
    ∃ (s : Finset Resolved) (d : ℝ), 0 < d ∧ ∀ y, ∃ x ∈ s,
      y ∈ (boxFrame x).chart.source ∧
      ball ((boxFrame x).chart y) d ⊆ (boxFrame x).chart.target := by
  classical
  let e := fun x => (boxFrame x).chart
  have get (x) := Metric.isOpen_iff.mp (e x).open_target _ ((e x).map_source (boxFrame x).in_source)
  choose r rp inc using get
  let U := fun x => (e x).source ∩ (e x) ⁻¹' ball (e x x) (r x/2)
  have op (x) : IsOpen (U x) := (e x).isOpen_inter_preimage isOpen_ball
  have cov : (univ : Set Resolved) ⊆ ⋃ x, U x := fun x _ =>
    mem_iUnion.mpr ⟨x,(boxFrame x).in_source,mem_ball_self (half_pos (rp x))⟩
  obtain ⟨s,sub⟩ := isCompact_univ.elim_finite_subcover U op cov
  have sm : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ x ∈ s, d < r x/2 :=
    (eventually_all_finset s).mpr fun x _ => eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos (rp x)))
  have pos : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,bd⟩ := (pos.and sm).exists
  refine ⟨s,d,hd,?_⟩
  intro y
  obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (sub (mem_univ y))
  refine ⟨x,hx,hy.1,?_⟩
  intro z hz
  apply inc x
  have m : dist (e x y) (e x x) < r x/2 := hy.2
  have l : dist z (e x y) < d := hz
  exact (dist_triangle z (e x y) (e x x)).trans_lt (by linarith only [m,l,bd x hx])

def boxBase (i : ChartIndex) (ρ : ℝ) :=
  match i with
  | .window _ => ρ
  | .cap _ _ => 1

def boxFibre (i : ChartIndex) (ρ : ℝ) :=
  match i with
  | .window _ => ρ
  | .cap _ _ => ρ^2

def physicalBox (x y : Resolved) (a δ : ℝ) : Set C2 :=
  let F := boxFrame x
  let ρ := radiusAt a y
  rect (F.chart y) (δ*boxBase F.index ρ) (δ*boxFibre F.index ρ)

def boxMass (δ : ℝ) := unitMass / 2 * δ^4

theorem physical_volume {x y : Resolved} {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ)
    (sub : physicalBox x y a δ ⊆ (boxFrame x).chart.target) :
    let U := (boxFrame x).chart.symm '' physicalBox x y a δ
    MeasurableSet U ∧ boxMass δ * (radiusAt a y)^4 ≤ flatMeasure.real U := by
  let i := (boxFrame x).index
  let ρ := radiusAt a y
  have hp : 0 < ρ := ha.trans_le (radius_lower ha y)
  have hb : 0 < δ * boxBase i ρ := by cases i <;> simp [boxBase] <;> positivity
  have hf : 0 < δ * boxFibre i ρ := by cases i <;> simp [boxFibre] <;> positivity
  obtain ⟨meas,le⟩ := rect_volume (boxFrame x) _ hb hf sub
  refine ⟨meas,le_trans (le_of_eq ?_) le⟩
  change boxMass δ * ρ^4 = _
  cases i <;> simp only [boxBase,boxFibre,boxMass] <;> ring

theorem physical_cover :
    ∃ (s : Finset Resolved) (d : ℝ), 0 < d ∧ ∀ y, ∃ x ∈ s,
      y ∈ (boxFrame x).chart.source ∧ ∀ a ∈ Ioc (0:ℝ) 1, ∀ δ ∈ Ioc (0:ℝ) d,
        physicalBox x y a δ ⊆ (boxFrame x).chart.target := by
  obtain ⟨s,r,rp,get⟩ := finite_margin
  obtain ⟨D,dp,bd⟩ := RealGeometry.GaugeWeight.radius_upper
  let B := 1+D+D^2
  have bp : 0 < B := by unfold B;positivity
  refine ⟨s,r/B,div_pos rp bp,?_⟩
  intro y
  obtain ⟨x,hx,hy,inc⟩ := get y
  refine ⟨x,hx,hy,?_⟩
  intro a ha δ hd
  apply Subset.trans _ inc
  rw [←rect_same]
  have le := (le_div_iff₀ bp).mp hd.2
  have l := bd ha.1 ha.2 y
  have p := ha.1.trans_le (radius_lower ha.1 y)
  have u : radiusAt a y ^ 2 ≤ D^2 := pow_le_pow_left₀ p.le l 2
  have base (i) : boxBase i (radiusAt a y) ≤ B := by
    cases i <;> simp only [boxBase,B] <;> nlinarith
  have fibre (i) : boxFibre i (radiusAt a y) ≤ B := by
    cases i <;> simp only [boxFibre,B] <;> nlinarith
  exact Set.prod_mono (ball_subset_ball ((mul_le_mul_of_nonneg_left (base _) hd.1.le).trans le))
    (ball_subset_ball ((mul_le_mul_of_nonneg_left (fibre _) hd.1.le).trans le))

end Ricci5.Kummer.Forms.IndependentMarking
