import Ricci5.KummerOrbitParameterLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]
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

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


variable {M N : IndependentMarking} {A B : Mat} {δ : ℝ} {p q : Labels} {s t : Tip → Bool}

theorem ParameterChange.far_row (c : ParameterChange M N A B δ)
    (hm : M.Realizes p s) (hn : N.Realizes q t) (dm : M.densityClose) (dn : N.densityClose)
    {a b : RealCovector} (ha : SmoothCovector a) (hb : SmoothCovector b) (y : Resolved) :
    M.rowEnergy (b-a) y ≤ 4*M.exactEnergy a y + (4+12*δ)*N.exactEnergy b y := by
  have e (j) : (M.pairedDerivative b y j - M.pairedDerivative a y j)^2 ≤
      4 * (M.pairedDerivative a y j)^2 + 4 * (N.pairedDerivative b y j)^2 +
        4 * (δ * N.exactEnergy b y) := by
    nlinarith only [(c.rows hb y j).1,sq_nonneg (M.pairedDerivative b y j +
      M.pairedDerivative a y j),sq_nonneg (M.pairedDerivative b y j -
      2*N.pairedDerivative b y j),sq_nonneg (M.pairedDerivative a y j)]
  have cmp : M.rowEnergy (b-a) y ≤
      4*M.rowEnergy a y + 4*N.rowEnergy b y + 12*(δ*N.exactEnergy b y) := by
    simp only [rowEnergy,M.pairedDerivative_sub hb ha,Pi.sub_apply,dotProduct,Fin.sum_univ_three]
    linarith only [e 0,e 1,e 2]
  unfold exactEnergy at *
  linarith only [cmp,(M.energy_window hm a y (dm y) le_rfl).1,(N.energy_window hn b y (dn y) le_rfl).1,
    (M.energy_signs hm a y).2,(N.energy_signs hn b y).2]

theorem ParameterChange.far_gap (c : ParameterChange M N A B δ) (large : 1/24 ≤ δ)
    (hm : M.Realizes p s) (hn : N.Realizes q t) (dm : M.densityClose) (dn : N.densityClose)
    {a b : SmoothPotentialTriple} (ha : ∀ y, M.tripleEnergy a.val y ≤ 1/64)
    (hb : ∀ y, N.tripleEnergy b.val y ≤ 1/64) :
    M.energyGap b a ≤ 864 * flatMeasure.real univ * δ := by
  have row (y) : M.tripleRowEnergy (b.val-a.val) y ≤ 216 * δ := by
    have bd := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      c.far_row hm hn dm dn (a.property i) (b.property i) y
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at bd
    change M.tripleRowEnergy (b.val-a.val) y ≤
      4*M.tripleEnergy a.val y + (4+12*δ)*N.tripleEnergy b.val y at bd
    nlinarith only [bd,ha y,hb y,large,mul_le_mul_of_nonneg_left (hb y) c.nonneg]
  apply (M.energyGap_le_rows hm dm b a).trans
  have le := integral_mono ((M.rowGap_cont b a).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_const (μ:=flatMeasure) (216 * δ)) row
  rw [integral_const,smul_eq_mul] at le
  linarith only [le]

theorem ParameterChange.all_iterates (c : ParameterChange M N A B δ)
    (hm : M.Realizes p s) (hn : N.Realizes q t) (dm : M.densityClose) (dn : N.densityClose)
    (am : A * intersection p * Aᵀ = 1) (bn : B * intersection q * Bᵀ = 1)
    {u v : ℕ → SmoothPotentialTriple} {g f : GaugeMetric} (init : v 0 = u 0)
    (ea : ∀ n, M.SolvesBalanceStep g A (u n) (u (n+1)))
    (eb : ∀ n, N.SolvesBalanceStep f B (v n) (v (n+1)))
    (ha : ∀ n y, M.tripleEnergy (u n).val y ≤ 1/64)
    (hb : ∀ n y, N.tripleEnergy (v n).val y ≤ 1/64) (n : ℕ) :
    M.energyGap (v n) (u n) ≤ 864 * flatMeasure.real univ * δ := by
  rcases le_total δ (1/24) with near|far
  · exact c.iterates near hm hn dm dn am bn init ea eb ha hb n
  · exact c.far_gap far hm hn dm dn (ha n) (hb n)

end Ricci5.Kummer.Forms.IndependentMarking
