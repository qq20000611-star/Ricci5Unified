import Ricci5.KummerInversePair
import Ricci5.KummerConnectionIdentity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Paired estimates for the Christoffel symbols and their first derivatives.
Differentiating the inverse uses two copies of the inverse metric. The
product rule for the Christoffel symbols then uses at most two derivatives
of the metric. -/
noncomputable section
open Set
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel

variable {m n : MetricField} {S : Set E} {t α ε K : ℝ}

private def invDerivCost (K : ℝ) := 4 * (4 * (4 * (4 * invCost K * K) * invCost K))

private def gammaCost (K : ℝ) := 4 * |(1/2 : ℝ)| * (4 * (4 * invCost K * (K+K+K)))

private def gammaDerivCost (K : ℝ) :=
  4 * |(1/2 : ℝ)| * (4 * (4 * invDerivCost K * (K+K+K) + 4 * invCost K * (K+K+K)))

def connectionPairCost (K : ℝ) := max (invCost K) (max (gammaCost K) (gammaDerivCost K))

theorem connectionPairCost_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ connectionPairCost K :=
  (invCost_nonneg hK).trans (le_max_left _ _)

private theorem MetricPair.inv_deriv (h : MetricPair m n S t α ε K) (i k a : I) :
    PairedBox S t α ε (D (fun x => (m x)⁻¹ i k) a) (D (fun x => (n x)⁻¹ i k) a)
      (invDerivCost K) := by
  have p := PairedBox.sum (fun l => PairedBox.sum (fun b =>
    ((h.inverse i l).mul (h.first l b a) h.scale).mul (h.inverse b k) h.scale)
    h.scale) h.scale
  exact p.neg.of_eqOn (fun x hx => (inverse_entry_deriv (h.regLeft x hx) i k a).symm)
    (fun x hx => (inverse_entry_deriv (h.regRight x hx) i k a).symm)

private theorem MetricPair.gamma_box (h : MetricPair m n S t α ε K) (l i k : I) :
    PairedBox S t α ε (fun x => Γ m x l i k) (fun x => Γ n x l i k) (gammaCost K) := by
  have a := PairedBox.sum (fun b => (h.inverse l b).mul
    (((h.first k b i).add (h.first i b k) h.scale).sub (h.first i k b) h.scale)
    h.scale) h.scale
  exact (PairedBox.const (1/2) h.small).mul a h.scale

private theorem MetricPair.gamma_deriv (h : MetricPair m n S t α ε K) (l i k j : I) :
    PairedBox S t α ε (D (fun x => Γ m x l i k) j) (D (fun x => Γ n x l i k) j)
      (gammaDerivCost K) := by
  have first (b : I) := (h.inv_deriv l b j).mul
    (((h.first k b i).add (h.first i b k) h.scale).sub (h.first i k b) h.scale) h.scale
  have second (b : I) := (h.inverse l b).mul
    (((h.second k b i j).add (h.second i b k j) h.scale).sub (h.second i k b j) h.scale) h.scale
  have a := PairedBox.sum (fun b => (first b).add (second b) h.scale) h.scale
  have p := (PairedBox.const (1/2) h.small).mul a h.scale
  exact p.of_eqOn (fun x hx => (connection_entry_deriv (h.regLeft x hx) l i k j).symm)
    (fun x hx => (connection_entry_deriv (h.regRight x hx) l i k j).symm)

theorem MetricPair.connection (h : MetricPair m n S t α ε K) :
    ConnectionPair m n S t α ε (connectionPairCost K) where
  scale := h.scale
  small := h.small
  inverse i k := (h.inverse i k).mono (le_max_left _ _) h.small
  gamma l i k := (h.gamma_box l i k).mono ((le_max_left _ _).trans (le_max_right _ _)) h.small
  derivative l i k j := (h.gamma_deriv l i k j).mono
    ((le_max_right _ _).trans (le_max_right _ _)) h.small

end Ricci5.Kummer.Schauder.SecondOrder
