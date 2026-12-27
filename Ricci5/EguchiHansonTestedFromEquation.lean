import Ricci5.EguchiHansonStationaryEquation
import Ricci5.EguchiHansonAncientTensor

/-! Construct the former weak-test input from the actual stationary
tensor equation after the time and line derivatives have vanished. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms.FrameJet
variable {a : ℝ} {x : ℝ × Angle}
open AngularForms
variable {Q : Fin 3 → Coeff} {U B : Fin 3 → Family}
open Ricci5.PeriodMoments.QuaternionFrame Ricci5.Kummer.CapHeat Ricci5.CapMoments
variable {q : Coeff} {u b : Family}

theorem RegularPair.symbol_measurable (h : RegularPair a q u b) (ha : 0<a) :
    AEStronglyMeasurable (symbol a q) (metricEndVolume a a) := by
  apply end_measurable ha
  have c : ContinuousOn (fun y : EulerShell =>
      Real.sqrt (profile a y.1) • coefficient a b • periodQuaternion a y.1) (regularBox a) := by
    intro y m
    have pos : 0<y.1 := ha.trans m.1
    apply ContinuousAt.continuousWithinAt
    unfold profile periodQuaternion
    fun_prop (disch:=positivity)
  apply c.congr
  intro y m
  rw [symbol,if_pos m,h.value ha (pull_inside ha m)]
  simp only [rootProfile,pull,radial_shrink ha m.1]

theorem StationaryRep.tested (s : StationaryRep a q) (ha : 0<a) (c : CompactPair a q u b)
    (j : Fin 3) : TestedPair a 0 j q u b := by
  have z : hodgeD a u b=ᵐ[metricEndVolume a a](fun _ => 0) := static_hodge ha (c.rep ha) c (s.kernel ha c)
  have f (n) : forcingTest a 0 j q n=fun _ => 0 := by funext y; simp [forcingTest]
  refine ⟨c,aestronglyMeasurable_const.congr z.symm,(s.regular ha c).symbol_measurable ha,?_,?_,?_⟩
  · intro n
    refine (integrable_zero _ _ _).congr ?_
    filter_upwards [z] with y e
    simp [testEnergy,e]
  · intro n
    rw [f]
    exact integrable_zero _ _ _
  · intro n
    rw [f,integral_zero]
    have e : (fun y => inner ℝ (hodgeD a u b y)
        (squaredTest (hodgeD a u b) (symbol a q) n y))=ᵐ[metricEndVolume a a] fun _ => 0 := by
      filter_upwards [z] with y hy
      simp [hy]
    rw [integral_congr_ae e,integral_zero,mul_zero]

def heatEquationAt (a : ℝ) (Q : Fin 3 → Coeff) (G : OpenChart → Columns) :=
  ∀ y : EulerShell, ∀ _m : y∈regularBox a, ∀ t : pull a y∈inside,
    tensorLichnerowicz a (chartTensor a Q) (coords y)+
      adaptedEntries y.2.2.2 (G ⟨pull a y,t⟩)=0

theorem heat_split (ha : 0<a) (r : TensorRegularity a Q)
    (h : ∀ i, CompactPair a (Q i) (U i) (B i))
    (eq : heatEquationAt a Q 0) : ∀ i, TestedPair a 0 i (Q i) (U i) (B i) := by
  have e (y) (m : y∈regularBox a) : tensorLichnerowicz a (chartTensor a Q) (coords y)=0 := by
    have z : entries 0=0 := by
      funext i j
      change inner ℝ (0 : ℍ) (frame i)=0
      exact inner_zero_left _
    simpa only [Pi.zero_apply,adaptedEntries,z,Matrix.mul_zero,Matrix.zero_mul,add_zero]
      using eq y m (pull_inside ha m)
  exact fun i => (r.split ha h e i).tested ha (h i) i

end Ricci5.EguchiHanson.Link
