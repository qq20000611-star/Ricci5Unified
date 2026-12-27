import Ricci5.KummerMetricEntryBox
import Ricci5.KummerLoweredConnection

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Quantitative bounds for the three coefficients of the rough
equation in terms of inverse entries and two metric derivatives. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
namespace MetricBounds
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {m : MetricField} {α t L : ℝ} {S : Set E} {p x : E}

def lowerSize (L : ℝ) := L+L+L
def gammaSize (L : ℝ) := 2*1*(4*(2*L*lowerSize L))
def derivSize (L : ℝ) := 4*(2*L*(2*1*lowerSize L + 4*(2*L*gammaSize L)))

theorem EntryBoxes.lower (b : EntryBoxes m S t α L) (ht : 0≤t) (k i j : I) :
    Box S t α (lowerChange m k i j) (lowerSize L) :=
  ((b.first j k i).add (b.first i k j) ht).sub (b.first i j k) ht

theorem EntryBoxes.lower_partial (b : EntryBoxes m S t α L) (ht : 0≤t)
    (reg : ∀ x∈S, RegularAt m x) (k i j a : I) :
    Box S t α (D (lowerChange m k i j) a) (lowerSize L) :=
  box_congr (((b.second j k i a).add (b.second i k j a) ht).sub (b.second i j k a) ht)
    (fun _ hx => lowerChange_deriv (reg _ hx) k i j a)

theorem EntryBoxes.gamma (b : EntryBoxes m S t α L) (ht : 0≤t) (k i j : I) :
    Box S t α (fun z => Γ m z k i j) (gammaSize L) :=
  (box_const ht S α).mul
    (Box.sum (fun l => (b.inverse k l).mul (b.lower ht l i j) ht) ht) ht

theorem EntryBoxes.partial_gamma (b : EntryBoxes m S t α L) (ht : 0≤t)
    (reg : ∀ x∈S, RegularAt m x) (k i j a : I) :
    Box S t α (D (fun z => Γ m z k i j) a) (derivSize L) := by
  have term (l : I) := (b.inverse k l).mul
    (((box_const ht S α).mul (b.lower_partial ht reg l i j a) ht).sub
      (Box.sum (fun q => (b.first l q a).mul (b.gamma ht q i j) ht) ht) ht) ht
  exact box_congr (Box.sum term ht) (fun _ hx => raised_deriv (reg _ hx) k i j a)

theorem EntryBoxes.connection (b : EntryBoxes m S t α L) (ht : 0≤t)
    (reg : ∀ x∈S, RegularAt m x) :
    ConnectionBounds m 1 S t α (max L (max (gammaSize L) (derivSize L))) := by
  refine ⟨fun i j => ?_,fun k i j => (b.gamma ht k i j).mono
    ((le_max_left _ _).trans (le_max_right _ _)),fun k i j a =>
    (b.partial_gamma ht reg k i j a).mono ((le_max_right _ _).trans (le_max_right _ _))⟩
  exact (box_congr (b.inverse i j) (fun _ _ => one_mul _)).mono (le_max_left _ _)

end MetricBounds
end Physical
end Ricci5.Kummer.Concentration
