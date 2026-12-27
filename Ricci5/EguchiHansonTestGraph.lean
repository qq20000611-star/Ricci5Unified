import Ricci5.EguchiHansonNormalTest
import Ricci5.EguchiHansonCutModeSpace

/-! Integration by parts for the actual transverse tests. The graph
symmetry here was proved for this domain by the desingularized Green
identity, including the bolt. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet AngularForms.RadialTest
open Ricci5.PeriodMoments.QuaternionFrame
variable {a R b : ℝ}
namespace ShellTests

def testTensor (a R : ℝ) (i : Fin 3) :=
  RadialTest.mode (testAmplitude (a^4) R) (signedAxis i)

theorem pull_mode (ha : 0<a) (i : Fin 3) {y : EulerShell} (m : y∈regularBox a) :
    adaptedEntries y.2.2.2 (modeField a i (toOpen ha y))=
      a^2 • tensorMode a (signedAxis i) (coords y) := by
  rw [modeField,toOpen_eq ha m,pull]
  simp only [radial_shrink ha m.1]
  exact projected_mode a (coords y) i

theorem trial_tensor (ha : 0<a) (R : ℝ) (i : Fin 3) :
    ∀ᵐ y ∂metricEndVolume a a, fibreEntries (trial ha R i) y=testTensor a R i (coords y) := by
  filter_upwards [ae_box ha,ae_of_ae_map (toOpen_meas ha).aemeasurable (trial_rep ha R i)]
    with y m h
  rw [fibreEntries,←h,cutField,distanceR_pull ha m,adapted_smul,pull_mode ha i m]
  simp only [testTensor,RadialTest.mode,testAmplitude,tensorMode,modeAmplitude,smul_smul]
  change (cut R y.1*(a^2*(a^2/y.1^4))) • _=(cut R y.1*(a^4/y.1^4)) • _
  congr 1
  ring

theorem image_tensor (ha : 0<a) (hR : 0<R) (i : Fin 3) :
    ∀ᵐ y ∂metricEndVolume a a, fibreEntries (residue ha hR i) y=
      tensorLichnerowicz a (testTensor a R i) (coords y) := by
  filter_upwards [ae_box ha,ae_of_ae_map (toOpen_meas ha).aemeasurable (residue_rep ha hR i)]
    with y m h
  have hy : coords y∈chart a := ⟨m.1,m.2.1⟩
  rw [fibreEntries,←h,cutResidue,distanceR_pull ha m,adapted_smul,pull_mode ha i m,
    testTensor,test_lich ha hy]
  simp only [tensorMode,modeAmplitude,smul_smul]
  change (errorFactor a R y.1*(a^2*(a^2/y.1^4))) • _=(errorFactor a R y.1*(a^4/y.1^4)) • _
  congr 1
  ring

theorem test_graph (ha : 0<a) (hR : 0<R) (i : Fin 3) :
    FibreGraph (trial ha R i) (residue ha hR i) (projected (testTensor a R i)) :=
  graph_of_equation (normal_test ha (a^4) R (signedAxis i))
    (fun y _ => mode_sym _ _ _) (fun y _ => mode_trace _ _ _)
    (trial_tensor ha R i) (image_tensor ha hR i)

def density (ha : 0<a) (R : ℝ) (i : Fin 3) : Fibre ha := (a^4)⁻¹ • trial ha R i
def defect (ha : 0<a) (hR : 0<R) (i : Fin 3) : Fibre ha := (a^4)⁻¹ • residue ha hR i

theorem adjoint (ha : 0<a) (hR : 0<R) {w Lw : Fibre ha} {F}
    (sol : FibreGraph w Lw F) (i : Fin 3) :
    ⟪density ha R i,Lw⟫=⟪defect ha hR i,w⟫ :=
  ((test_graph ha hR i).smul ((a^4)⁻¹)).symmetric sol

theorem defect_rep (ha : 0<a) (hR : 0<R) (i : Fin 3) :
    dualResidue a R i=ᵐ[chartVol ha] defect ha hR i := by
  filter_upwards [residue_rep ha hR i,Lp.coeFn_smul ((a^4)⁻¹) (residue ha hR i)] with x e f
  rw [defect,f,dualResidue,e]
  rfl

end ShellTests

end Ricci5.EguchiHanson.Link
