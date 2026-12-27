import Ricci5.KummerOrbitMarkedMap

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


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instGridErrorMassTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R C L : ℝ} {s : Labels → ModeSlice P R}
    {S : Set Labels} {B J H : ℕ → ℝ} {l : List ModeIncrement} {u p : Labels}

theorem ModeRowMass.congr {f g : Resolved → Period} {K : ℝ}
    (h : ModeRowMass f K) (e : g =ᵐ[flatMeasure] f) : ModeRowMass g K := by
  obtain ⟨a,i,k,b⟩ := h
  refine ⟨a,i,k,?_⟩
  filter_upwards [e,b] with y hy by'
  rwa [hy]

theorem moment_row_mass (per : ∀ x ∈ S, (s x).AtPeriod (relativePeriod (R^8) p x) L)
    (size : ∀ x ∈ S, ‖p+x‖ ≤ C) (i : Tip) (grid : ModeGrid S l u) :
    ModeRowMass (modeDelta l (fun x => (s x).momentRow i) u) (3*(|C|+1)^2 * (R^8)^4) := by
  apply ModeRowMass.uniform
  intro y j
  rw [modeDelta_eval,mul_comm (|C|+1)]
  exact grid_moment per size i j grid

def orbitHarmonicCost (B J : ℕ → ℝ) (C : ℝ) (n : ℕ) :=
  4^n * (J n * gridMax (harmonicGridCost C B) n)

theorem orbit_harmonic_mass (orb : OrbitGridBound s S J) (op : GridOperatorBound s S B)
    (per : ∀ x ∈ S, (s x).AtPeriod (relativePeriod (R^8) p x) L)
    (hr : R ≤ 1) (size : ∀ x ∈ S, ‖p+x‖ ≤ C) (i : Tip) (grid : ModeGrid S l u) :
    ModeRowMass (modeDelta l (fun x => (s x).orbitMap ((s x).harmonic i)) u)
      (orbitHarmonicCost B J C l.length * (R^8)^4) := by
  unfold orbitHarmonicCost
  rw [mul_assoc (4^l.length)]
  apply modeDelta_product (A:=fun x => (s x).orbitMap) (f:=fun x => (s x).harmonic i) grid
  intro r q len x y hx hy
  have e : q.length ≤ l.length := by omega
  exact orb l.length r (by omega) x hx y hy.base _ _
    ((grid_harmonic op per hr size i hy).mono (gridMax_le (harmonicGridCost C B) e))

def markedSourceCost (B J H : ℕ → ℝ) (C : ℝ) (n : ℕ) :=
  2*(markedGridCost H C n + 2*(3*(|C|+1)^2 + orbitHarmonicCost B J C n))

theorem marked_source_mass (orb : OrbitGridBound s S J) (op : GridOperatorBound s S B)
    (defect : GridDefectBound s S H) (hp : ∀ n, 0 ≤ H n)
    (per : ∀ x ∈ S, (s x).AtPeriod (relativePeriod (R^8) p x) L)
    (cal : ∀ x ∈ S, (s x).Calibrated (relativePeriod (R^8) p x))
    (hr : R ≤ 1) (size : ∀ x ∈ S, ‖p+x‖ ≤ C) (i : Tip) (grid : ModeGrid S l u) :
    ModeRowMass (modeDelta l (fun x => (s x).markedMap ((s x).error i)) u)
      (markedSourceCost B J H C l.length * (R^8)^4) := by
  have e := grid.ae_eq (fun x _ => (s x).marked_equation i)
  apply ModeRowMass.congr _ e
  change ModeRowMass (modeDelta l ((fun x => (s x).markedProjection i) -
    ((fun x => (s x).momentRow i) - (fun x => (s x).orbitMap ((s x).harmonic i)))) u) _
  rw [modeDelta_sub,modeDelta_sub,Pi.sub_apply,Pi.sub_apply]
  exact ((defect.marked hp per cal size i grid).sub
    ((moment_row_mass per size i grid).sub (orbit_harmonic_mass orb op per hr size i grid))).mono
      (by unfold markedSourceCost; exact le_of_eq (by ring))

def gridErrorCost (B J H : ℕ → ℝ) (C L : ℝ) :=
  gridEnergyRate (128/5) L (markedMapCost B J) (markedSourceCost B J H C)

/-- Every mixed relative difference of α − H has squared integral O(a⁴).
All step sizes can be chosen independently, including at order zero. -/
theorem grid_error_mass (orb : OrbitGridBound s S J) (op : GridOperatorBound s S B)
    (defect : GridDefectBound s S H) (hp : ∀ n, 0 ≤ H n) (jp : ∀ n, 0 ≤ J n)
    (per : ∀ x ∈ S, (s x).AtPeriod (relativePeriod (R^8) p x) L)
    (cal : ∀ x ∈ S, (s x).Calibrated (relativePeriod (R^8) p x))
    (hr : R ≤ 1) (size : ∀ x ∈ S, ‖p+x‖ ≤ C) (i : Tip) (grid : ModeGrid S l u) :
    ModeEnergyBound (s u) (modeDelta l (fun x => (s x).error i) u)
      (gridErrorCost B J H C L l.length * (R^8)^4) := by
  apply grid_energy_map (γ:=128/5) (f:=fun x => (s x).error i) (by norm_num)
    (D:=(R^8)^4) (by positivity) _ (orb.marked op jp hr) _ _ _ l le_rfl u grid
  · exact fun x hx => (per x hx).2.2.2.2.2.2 i
  · exact fun _ _ _ g => marked_source_mass orb op defect hp per cal hr size i g
  · exact fun r _ x _ _ e => (s x).marked_coercive
      (modeDelta_mem (modeErrorSpan P R) r (fun v => (s v).error i) (fun v => (s v).error_mem i)) e

end Ricci5.Kummer.Forms.IndependentMarking
