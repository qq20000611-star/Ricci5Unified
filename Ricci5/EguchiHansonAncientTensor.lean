import Ricci5.EguchiHansonSymbolEstimate
import Ricci5.EguchiHansonClassifiedTensor
import Ricci5.CapAncientCore

/-! The horizontal tensor branch of the ancient argument. Replace the
stationary kernel hypothesis by the tested heat equation and the
regularity of the three compactified form pairs. -/
noncomputable section
open Set MeasureTheory
open scoped Quaternion RealInnerProductSpace Classical
namespace Ricci5.EguchiHanson.Link
open PeriodForm Ricci5.PeriodMoments.QuaternionFrame Ricci5.Kummer.CapHeat Ricci5.CapMoments
open AngularForms

abbrev OpenChart := ↥inside

def modeField (a : ℝ) (i : Fin 3) (x : OpenChart) :=
  rotatedMode x.val.2.2.2 (periodQuaternion a (radial a x.val.1)) i

def assemble (Q : Fin 3 → Coeff) (x : OpenChart) :=
  ∑ i, rotatedMode x.val.2.2.2 (Q i x.val) i

def forcingTest (a : ℝ) (G : OpenChart → Columns) (j : Fin 3) (q : Coeff)
    (n : ℕ) (y : EulerShell) : ℝ :=
  if h : pull a y∈inside then
    (exhaust n y)^2*⟪G ⟨pull a y,h⟩,rotatedMode y.2.2.2 (q (pull a y)) j⟫
  else 0

/-- Component test with the radial cutoff squared. G is c ∂zz u − ∂t u.
The forcing term must have an ordinary integrable representative. -/
structure TestedPair (a : ℝ) (G : OpenChart → Columns) (j : Fin 3) (q : Coeff)
    (u b : Family) : Prop extends CompactPair a q u b where
  field : AEStronglyMeasurable (hodgeD a u b) (metricEndVolume a a)
  symb : AEStronglyMeasurable (symbol a q) (metricEndVolume a a)
  energy : ∀ n, Integrable (testEnergy (hodgeD a u b) n) (metricEndVolume a a)
  source : ∀ n, Integrable (forcingTest a G j q n) (metricEndVolume a a)
  equation : ∀ n, 4*(∫ y, ⟪hodgeD a u b y,squaredTest (hodgeD a u b) (symbol a q) n y⟫
    ∂metricEndVolume a a)=(∫ y, forcingTest a G j q n y ∂metricEndVolume a a)

variable {a : ℝ} {Q : Fin 3 → Coeff} {U B : Fin 3 → Family}

theorem TestedPair.homogeneous {j : Fin 3} {q : Coeff} {u b : Family}
    (h : TestedPair a 0 j q u b) (ha : 0<a) : RegularPair a q u b := by
  refine h.toCompactPair.toRegular ha ⟨h.field,h.symb,h.energy,?_⟩
  intro n
  have z : forcingTest a 0 j q n=fun _ => 0 := by funext y; simp [forcingTest]
  have eq := h.equation n
  rw [z,integral_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

theorem tested_classification (ha : 0<a) (h : ∀ j, TestedPair a 0 j (Q j) (U j) (B j)) :
    (∀ x, assemble Q x=∑ i, coefficient a (B i) • modeField a i x) ∧
    (∀ x∈inside, inAdaptedFrame Q x=tensorMode a (periodVector B) (point a x.1 x.2)) ∧
    (∀ y∈chart a, tensorLichnerowicz a (tensorMode a (periodVector B)) y=0) := by
  have r := fun j => (h j).homogeneous ha
  refine ⟨?_,classified_tensor ha r⟩
  intro x
  exact Finset.sum_congr rfl fun j _ => by
    rw [(r j).value ha x.property,rotated_smul]; rfl

/-- The original time and axial derivative energy hypotheses are retained.
Testing is required only at the terminal slice and the chosen axial point. -/
theorem ancient_tensor_zero {μ : Measure OpenChart} [μ.IsOpenPosMeasure]
    {c T : ℝ} {u : Profile OpenChart Columns} (ha : 0<a) (hc : 0<c)
    (p : AncientDerivatives μ c T u)
    (bound : ∀ x, ∃ M, ∀ t≤T, ∀ z, ‖u t z x‖≤M)
    (z : ℝ) (con : Continuous (u T z)) (rep : u T z=assemble Q)
    (test : ∀ j, TestedPair a (c • p.uzz T z-p.ut T z) j (Q j) (U j) (B j))
    (limits : ∀ j, MaterialLimit μ (modeField a j) (u T z)) : u T z=0 := by
  rw [p.axial_zero hc bound z,p.time_zero hc bound z,smul_zero,sub_zero] at test
  apply material_kernel_zero con _ limits
  exact ⟨fun i => coefficient a (B i),fun x =>
    (congrFun rep x).trans ((tested_classification ha test).1 x)⟩

end Ricci5.EguchiHanson.Link
