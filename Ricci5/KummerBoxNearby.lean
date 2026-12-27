import Ricci5.KummerParametricMetric
import Ricci5.KummerParametricRow
import Ricci5.KummerRowNearby

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A single compact family of smooth positive matrices provides a
uniform NearbyMetric constant. The patch labels can be chosen afresh
for each background, without continuity assumptions on those labels. -/
noncomputable section
open Metric Set
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {o : X → E} {t ρ δ : ℝ} {g : (ℝ × X) → MetricField}

theorem SmoothMetricBox.nearby {α : ℝ} (h : SmoothMetricBox S o t ρ δ g)
    (hd : 0 < δ) (le : δ ≤ 1) (ha : 0 < α) (hb : α < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      (a : Resolved → X), (∀ y, a y ∈ S) → (∀ y, o (a y) = (p y).center) →
      (∀ y, EqOn (g (t,a y)) ((p y).metric P) (ball (p y).center δ)) →
      ∀ b ∈ closedBall t ρ, ∀ ε : ℝ, dist b t ≤ ε →
        NearbyMetric P p α δ ε K (fun y => g (b,a y)) := by
  obtain ⟨C,hC,inv⟩ := h.inverse_bound
  apply nearby_of_row_bounds (S:=S) (o:=o) (t:=t) (g:=g) (α:=α) h.radius hd hC
  · exact fun _ hq _ hz _ hx => h.regular hq hz hx
  · exact fun q hq b hz x hx => inv ((b,q),x) ⟨hz,hq,hx⟩
  intro i
  let F : (ℝ × X) × E → E := fun z j => g z.1 z.2 i j
  have sm (z : (ℝ × X) × E) (hz : z ∈ chartCylinder S o t ρ δ) :
      ContDiffAt ℝ (⊤ : ℕ∞) F z := contDiffAt_pi.mpr (fun j => h.smooth z hz i j)
  exact parametric_row h.compact h.centers h.radius hd le ha hb sm

end Ricci5.Kummer.RealGeometry
