import Ricci5.KummerRelativeBox
import Ricci5.KummerMetricBoxJoin
import Ricci5.KummerCapParameter

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A single compact parameter space covers the three kinds of charts.
The label of each point stays fixed as the cap area varies. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart HodgeAffine
open Schauder Schauder.SecondOrder Concentration Concentration.Physical
open Concentration.Physical.CutMetric Annular

abbrev AreaLabel := ℝ × ShellLabel × (ℝ × E × E)

def areaLabels (ε δ : ℝ) : Set AreaLabel :=
  joinLabels (shellLabels ε) (joinLabels (closedBall (0:E) δ⁻¹) (closedBall (0:E) δ⁻¹))

def areaCenter : AreaLabel → E := joinCenter Prod.snd (joinCenter id id)

def areaProfile : (ℝ × AreaLabel) → MetricField :=
  joinMetric shellMetric (joinMetric (fun w => gram w.1) (fun _ => FlatCone.flatMetric 1))

def areaLabel (P : BackgroundScale) : SchauderPatch → AreaLabel
  | .cone _ _ r z => (0,coneLabel P r z,0)
  | .cap _ _ z => (1,0,0,coord z,0)
  | .flat x => (1,0,1,0,x)

theorem areaLabel_center (P : BackgroundScale) (A : SchauderPatch) :
    areaCenter (areaLabel P A) = A.center := by
  cases A <;> simp [areaCenter,areaLabel,SchauderPatch.center,coneLabel]

theorem areaLabel_mem {δ ε : ℝ} {P : BackgroundScale} {y : Resolved} {A : SchauderPatch}
    (small : SmallScale P ε) (h : A.valid P y δ) : areaLabel P A ∈ areaLabels ε δ := by
  have mem : A.center ∈ closedBall (0:E) δ⁻¹ := mem_closedBall_zero_iff.mpr h.2.1
  cases A with
  | flat x => exact mem_joinLabels_right (mem_joinLabels_right mem)
  | cap k i z => exact mem_joinLabels_right (mem_joinLabels_left mem)
  | cone k i r z => exact mem_joinLabels_left (coneLabel_mem small h.1.2.1 h.1.1.2.1)

theorem area_profile_box :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/4 →
      SmoothMetricBox (areaLabels ε δ) areaCenter 1 (1/2) δ areaProfile := by
  obtain ⟨ε,he,shell⟩ := shell_metric_box
  refine ⟨ε,he,?_⟩
  intro δ hd le
  have flat : SmoothMetricBox (closedBall (0:E) δ⁻¹) id 1 (1/2) δ
      (fun _ : ℝ × E => FlatCone.flatMetric 1) := by
    refine ⟨isCompact_closedBall _ _,continuous_id,by norm_num,fun _ _ _ _ => contDiffAt_const,?_⟩
    intro z _
    simp only [FlatCone.flatMetric,one_smul]
    exact Matrix.PosDef.one
  exact (shell le).join ((cap_parameter_box hd).join flat)

end Ricci5.Kummer.RealGeometry
