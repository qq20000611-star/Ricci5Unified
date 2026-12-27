import Ricci5.KummerPathResponse
import Ricci5.KummerSmoothJetDescent
import Ricci5.KummerLocalGaugeJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Evaluate the raised field by its sixteen coordinate responses.
This formula is local in the fibre and global in the velocity. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder.SecondOrder Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
local notation "∞" => (⊤ : ℕ∞)
variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ : ℝ}

theorem response_shift_sum (m : ℝ) (u h : Tip → ℝ)
    (L : (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ)
    (y : Resolved) {x : E} (hx : x ∈ ball (p y).center δ) :
    additiveShift m u (L h) y x =
      ∑ i, h i • additiveShift m u (L (Pi.single i 1)) y x := by
  have basis : h = ∑ i, h i • (Pi.single i 1 : Tip → ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  let A := chartGaugeCLM P (p:=p) ν α y hx
  let g := (additiveCharts m P p u y x)⁻¹
  change g *ᵥ A (L h) = ∑ i, h i • (g *ᵥ A (L (Pi.single i 1)))
  conv_lhs => rw [basis]
  simp only [map_sum,map_smul,mulVec_sum,mulVec_smul]

theorem response_shift_smooth {m : ℝ} {u : Tip → ℝ} (hd : 0 < δ)
    (L : (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ)
    (get : ∀ i, ∃ w : (Tip → ℝ) → WeightedC2 P p ν α δ,
      L (Pi.single i 1) = w u ∧ SmoothSpatialJets m u (Pi.single i 1) w)
    (h : Tip → ℝ) (y : Resolved) :
    ContDiffOn ℝ ∞ (additiveShift m u (L h) y) (ball (p y).center (δ/2)) := by
  have sm (i : Tip) : ContDiffOn ℝ ∞ (additiveShift m u (L (Pi.single i 1)) y)
      (ball (p y).center (δ/2)) := by
    obtain ⟨w,e,reg⟩ := get i
    rw [e]
    simpa only [iteratedFDeriv_zero_apply] using (reg 0 Fin.elim0 y).1
  apply (ContDiffOn.sum (s:=Finset.univ)
    (fun i _ => (contDiffOn_const (c:=h i)).smul (sm i))).congr
  intro x hx
  exact response_shift_sum m u h L y (ball_subset_ball (half_lt_self hd).le hx)

end Ricci5.Kummer.RealGeometry
