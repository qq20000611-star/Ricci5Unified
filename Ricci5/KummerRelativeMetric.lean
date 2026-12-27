import Ricci5.KummerRelativeAtlas
import Ricci5.KummerCapAreaPeriod
import Ricci5.KummerCapAreaRescale
import Ricci5.KummerBoxJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Metric matrices on a fixed atlas of the resolved Kummer surface.
Only the physical background changes. In a cap the coordinate rescaling
in particular still uses P, not the new area scale. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart HodgeAffine
open Schauder Schauder.SecondOrder Concentration Concentration.Physical
open Concentration.Physical.CutMetric Annular

def areaMatrix (P Q : BackgroundScale) : SchauderPatch → MetricField
  | .cap .. => CapBlowup.rescale P (CapBlowup.background Q)
  | .cone k i r z => (SchauderPatch.cone k i r z).metric Q
  | .flat x => (SchauderPatch.flat x).metric Q

def areaPath (P : BackgroundScale) (p : Resolved → SchauderPatch) (b : ℝ) : ChartMetrics :=
  fun y => areaMatrix P (capScaleChange P b) (p y)

theorem areaPath_one (P : BackgroundScale) (p : Resolved → SchauderPatch) (y : Resolved) :
    areaPath P p 1 y = (p y).metric P := by
  rw [areaPath,capScaleChange_one]
  cases p y <;> rfl

theorem areaMatrix_eq {P Q : BackgroundScale} {b δ : ℝ} {A : SchauderPatch} {y : Resolved}
    (h : A.valid P y δ) (le : δ ≤ 1/4) (hb : 0 < b)
    (ha : Q.a = P.a*b) (hs : Q.S = P.S) :
    EqOn (areaProfile (b,areaLabel P A)) (areaMatrix P Q A) (closedBall A.center δ) := by
  cases A with
  | flat x =>
    simp only [areaLabel,areaProfile,joinMetric_right,areaMatrix,SchauderPatch.metric]
    exact Set.eqOn_refl _ _
  | cap k i z =>
    simp only [areaLabel,areaProfile,joinMetric_right,joinMetric_left,areaMatrix]
    intro x hx
    have inCap := h.2.2 hx
    rw [← cap_area_background_eq ha hs]
    exact (cap_area_rescale P hb inCap.2).symm
  | cone k i r z =>
    simp only [areaLabel,areaProfile,joinMetric_left,areaMatrix]
    exact (cone_relative_read h.1.1.1 ha hs k i h.1.1.2.1).symm.mono
      (closedBall_subset_closedBall le)

theorem areaPath_eq {P : BackgroundScale} {p : Resolved → SchauderPatch} {δ : ℝ}
    (small : SmallScale P capScaleThreshold) (valid : ∀ y, (p y).valid P y δ)
    (le : δ ≤ 1/4) {b : ℝ} (hb : b ∈ closedBall (1:ℝ) (1/2)) (y : Resolved) :
    EqOn (boxMetrics areaProfile (areaLabel P ∘ p) b y) (areaPath P p b y)
      (ball (p y).center δ) := by
  have hi := mem_closedBall.mp hb
  rw [Real.dist_eq,abs_le] at hi
  exact (areaMatrix_eq (valid y) le (by linarith only [hi.1] : 0 < b)
    (capScaleChange_a small hb) (capScaleChange_S P b)).mono ball_subset_closedBall

end Ricci5.Kummer.RealGeometry
