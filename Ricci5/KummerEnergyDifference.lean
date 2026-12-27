import Ricci5.KummerEnergyNormalizer

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Pointwise estimate of the output rows, without chart constants. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix


def tripleEnergy (M : IndependentMarking) (a : Potentials) (y : Resolved) :=
  ∑ i, M.exactEnergy (a i) y

def tripleRowEnergy (M : IndependentMarking) (a : Potentials) (y : Resolved) :=
  ∑ i, M.rowEnergy (a i) y

theorem tripleEnergy_nonneg (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (a : Potentials) (y : Resolved) : 0 ≤ M.tripleEnergy a y :=
  Finset.sum_nonneg fun _ _ => M.exactEnergy_nonneg h _ _

theorem gramForcing_energy_difference (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (A : Mat) (a b : SmoothPotentialTriple) (y : Resolved) (i j : Fin 3) :
    (M.gramForcing A b.val y i j - M.gramForcing A a.val y i j)^2 ≤
      (M.exactEnergy ((b.val-a.val) i) y * M.exactEnergy (b.val j) y +
       M.exactEnergy (a.val i) y * M.exactEnergy ((b.val-a.val) j) y)/2 := by
  have e : M.gramForcing A b.val y i j - M.gramForcing A a.val y i j =
      -(M.quadraticRows b.val y i j - M.quadraticRows a.val y i j)/2 := by
    simp only [gramForcing,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
    ring
  rw [e,M.quadraticRows_difference]
  simp only [Pi.sub_apply]
  linarith only [M.exact_pair_cauchy h (b.val i - a.val i) (b.val j) y,
    M.exact_pair_cauchy h (a.val i) (b.val j - a.val j) y,
    sq_nonneg (M.testMoment (b.val i - a.val i) (exactTest (b.val j)) y -
      M.testMoment (a.val i) (exactTest (b.val j - a.val j)) y)]

theorem SolvesBalanceStep.row_difference {M : IndependentMarking} {g : GaugeMetric}
    {A : Mat} {a b u v : SmoothPotentialTriple} (ea : M.SolvesBalanceStep g A a u)
    (eb : M.SolvesBalanceStep g A b v) {p : Labels} (hn : A * intersection p * Aᵀ = 1)
    (y : Resolved) (i : Fin 3) :
    M.rowEnergy ((v.val-u.val) i) y ≤
      ∑ j, (M.gramForcing A b.val y i j - M.gramForcing A a.val y i j)^2 := by
  rw [Pi.sub_apply,rowEnergy,M.pairedDerivative_sub (v.property i) (u.property i),
    (eb i).2,(ea i).2,Pi.sub_apply,balancedData,balancedData,←Matrix.mulVec_sub]
  simpa only [dotProduct,Pi.sub_apply,sq] using
    normalizer_inverse_nonexpansive hn (M.gramForcing A b.val y i - M.gramForcing A a.val y i)

theorem SolvesBalanceStep.triple_difference {M : IndependentMarking} {g : GaugeMetric}
    {A : Mat} {a b u v : SmoothPotentialTriple} (ea : M.SolvesBalanceStep g A a u)
    (eb : M.SolvesBalanceStep g A b v) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (hn : A * intersection p * Aᵀ = 1) (y : Resolved) :
    M.tripleRowEnergy (v.val-u.val) y ≤ M.tripleEnergy (b.val-a.val) y *
      ((M.tripleEnergy a.val y + M.tripleEnergy b.val y)/2) := by
  calc
    _ ≤ ∑ i, ∑ j, (M.exactEnergy ((b.val-a.val) i) y * M.exactEnergy (b.val j) y +
       M.exactEnergy (a.val i) y * M.exactEnergy ((b.val-a.val) j) y)/2 :=
      Finset.sum_le_sum fun i _ => (ea.row_difference eb hn y i).trans
        (Finset.sum_le_sum fun j _ => M.gramForcing_energy_difference h A a b y i j)
    _ = _ := by
      simp only [tripleEnergy,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,
        ← Finset.sum_mul]
      ring


end Ricci5.Kummer.Forms.IndependentMarking
