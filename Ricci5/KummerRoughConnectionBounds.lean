import Ricci5.KummerBoxAlgebra
import Ricci5.KummerRoughSystem

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! All Christoffel terms in the actual one-form equation. No estimate
on second derivatives of the one-form is used on the right. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder
open LocalMetric
namespace SecondOrder
local notation "D" => partialDeriv
open LocalMetric.ShiftedSlice Matrix
local notation "Γ" => christoffel
variable {m : MetricField} {v : E → E} {S : Set E} {α t L M r : ℝ}

structure ConnectionBounds (m : MetricField) (r : ℝ) (S : Set E) (t α L : ℝ) : Prop where
  inverse : ∀ i k, Box S t α (fun x => r*(m x)⁻¹ i k) L
  gamma : ∀ l i k, Box S t α (fun x => Γ m x l i k) L
  derivative : ∀ l i k j, Box S t α (D (fun z => Γ m z l i k) j) L

theorem ConnectionBounds.restrict (h : ConnectionBounds m r S t α L)
    {S' : Set E} {s : ℝ} (sub : S' ⊆ S) (hs : 0≤s) (le : s≤t) (ha : 0≤α) :
    ConnectionBounds m r S' s α L :=
  ⟨fun i k => (h.inverse i k).restrict sub hs le ha,
    fun l i k => (h.gamma l i k).restrict sub hs le ha,
    fun l i k j => (h.derivative l i k j).restrict sub hs le ha⟩

def Combined (v : E → E) (S : Set E) (t α M : ℝ) : Prop :=
  ∀ j, Box S t α (entries v j) M ∧ ∀ i, Box S t α (chartGrad (entries v) j i) M

theorem ConnectionBounds.covariant (h : ConnectionBounds m r S t α L) (ht : 0≤t)
    (b : Combined v S t α M) (k j : I) :
    Box S t α (fun x => gradOne m v x k j) ((1+8*L)*M) := by
  rw [show (1+8*L)*M=M+4*(2*L*M) by ring]
  exact ((b j).2 k).sub (Box.sum (fun l => (h.gamma l k j).mul (b l).1 ht) ht) ht

theorem ConnectionBounds.remainder (h : ConnectionBounds m r S t α L) (ht : 0≤t)
    (b : Combined v S t α M) (i k j : I) :
    Box S t α (SecondOrder.remainder m v i k j) ((16*L*(2+8*L))*M) := by
  have a := Box.sum (fun l => (h.derivative l k j i).mul (b l).1 ht) ht
  have d := Box.sum (fun l => (h.gamma l k j).mul ((b l).2 i) ht) ht
  have z := Box.sum (fun l => (h.gamma l i k).mul (h.covariant ht b l j) ht) ht
  have w := Box.sum (fun l => (h.gamma l i j).mul (h.covariant ht b k l) ht) ht
  rw [show 16*L*(2+8*L)*M=4*(2*L*M)+4*(2*L*M)+
      4*(2*L*((1+8*L)*M))+4*(2*L*((1+8*L)*M)) by ring]
  exact ((a.add d ht).add z ht).add w ht

def loss (L : ℝ) := 512*L^2*(2+8*L)

theorem ConnectionBounds.lower (h : ConnectionBounds m r S t α L) (ht : 0≤t)
    (b : Combined v S t α M) (j : I) :
    Box S t α (SecondOrder.lower m r v j) (loss L * M) := by
  rw [show loss L * M=4*(4*(2*L*((16*L*(2+8*L))*M))) by unfold loss; ring]
  exact Box.sum (fun i => Box.sum
    (fun k => (h.inverse i k).mul (h.remainder ht b i k j) ht) ht) ht

end SecondOrder
end Ricci5.Kummer.Schauder
