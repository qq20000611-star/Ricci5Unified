import Ricci5.KummerAreaLieChange
import Ricci5.KummerAreaVectorChange

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The raised solution and its corrected variation on actual charts.
A single transition works for the whole interval of relative scales.
No Ricci-flatness assumption is made in the residual identity. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

open LocalMetric.OrthogonalSlice (fibreRicci)

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ b : ℝ}

def areaShift (b : ℝ) (w : WeightedC2 P p ν α δ) (y : Resolved) : E → E :=
  raisedOne (areaPath P p b y) (chartGauge w y)

theorem area_horizontal_residual {w : WeightedC2 P p ν α δ}
    (sm : SmallScale P capScaleThreshold) (le : δ ≤ 1/4) (hb : b ∈ ball (1:ℝ) (1/2))
    (eq : RadialGaugeEquation b w) {y : Resolved} (va : (p y).valid P y δ)
    {x : E} (hx : x ∈ ball (p y).center δ)
    (rg : LocalMetric.RegularAt (areaPath P p b y) x) (j : I) :
    bianchi (areaPath P p b y) (areaHorizontal b w y) x j =
      -∑ i, fibreRicci (areaPath P p b y) x i j * areaShift b w y x i :=
  raised_residual (w:=chartGauge w y) (T:=areaRate P (p y) b) rg
    (contDiffAt_pi.mp (chartGauge_regular w y hx))
    (area_rate_regular sm va le hb hx) (chartGauge_equation eq va hx) j

def AreaTransitions (P : BackgroundScale) (p : Resolved → SchauderPatch) (ν α δ : ℝ) : Prop :=
  ∀ y, ∀ x ∈ ball (p y).center δ,
    ∃ (z : Resolved) (F : E → E), F x = (p z).center ∧ ContDiffAt ℝ 3 F x ∧
      (∀ᶠ u in 𝓝 x, ∀ f v, (p y).read P 1 f u ⬝ᵥ v =
        (p z).read P 1 f (F u) ⬝ᵥ fderiv ℝ F u v) ∧
      ∀ᶠ u in 𝓝 x, ∀ b ∈ ball (1:ℝ) (1/2), ∀ w : WeightedC2 P p ν α δ,
        jac F u *ᵥ areaShift b w y u = areaShift b w z (F u) ∧
        (p y).scale P ^ 2 • areaHorizontal b w y u =
          (jac F u)ᵀ * ((p z).scale P ^ 2 • areaHorizontal b w z (F u)) * jac F u

theorem area_transitions (sm : SmallScale P capScaleThreshold) (hd : 0 < δ) (le : δ ≤ 1/4)
    (valid : ∀ y, (p y).valid P y δ)
    (reg : ∀ c ∈ ball (1:ℝ) (1/2), ∀ y, ∀ x ∈ ball (p y).center δ,
      LocalMetric.RegularAt (areaPath P p c y) x) (ν α : ℝ) : AreaTransitions P p ν α δ := by
  intro y x hx
  obtain ⟨z,F,hit,dF,pair,vec⟩ := area_vector_change valid hd reg y x hx
  have hz : F x ∈ ball (p z).center δ := hit.symm ▸ mem_ball_self hd
  refine ⟨z,F,hit,dF,pair,?_⟩
  filter_upwards [vec,isOpen_ball.mem_nhds hx,dF.continuousAt.eventually
    (isOpen_ball.mem_nhds hz),dF.eventually (by norm_num),
    eventually_eventually_nhds.mpr pair] with u hu hy hv df changeAt
  intro b hb w
  exact ⟨hu b hb ν (WeightedC2.toForm w),areaHorizontal_pair w sm (valid y) (valid z) le hb
    hy hv (fun c hc => reg c hc y) (fun c hc => reg c hc z) df changeAt⟩

end Ricci5.Kummer.RealGeometry
