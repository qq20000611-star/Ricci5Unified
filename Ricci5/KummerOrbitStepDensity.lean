import Ricci5.KummerOrbitWeightedCut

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

def derivMass (i : ChartIndex) (o : C2) (r t : ℝ) (χ : C2 → ℝ) (v : C2)
    (a : SmoothPotentialTriple) (x : C2) :=
  ∑ j, dCost χ v (scaledExact i o r t (a.val j)) x

def dataMass (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain] (o : C2)
    (r t : ℝ) (χ : C2 → ℝ) (v : C2) (A : Mat) (b : SmoothPotentialTriple) (x : C2) :=
  ∑ j, (2 * dCost χ v (M.zoomSeed i o r t A j) x + ‖scaledExact i o r t (b.val j) x‖^2)

def pairedCost (P : C2 → WedgeRows) (χ : C2 → ℝ) (v : C2) (Z : C2 → Two) (x : C2) :=
  dCost χ v (fun z => P z (Z z)) x + ‖Z x‖^2

theorem derivMass_nonneg (i : ChartIndex) (o : C2) (r t : ℝ) (χ : C2 → ℝ) (v : C2)
    (a : SmoothPotentialTriple) (x : C2) : 0 ≤ derivMass i o r t χ v a x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem derivMass_majorizes {i : ChartIndex} {o x : C2} {r t : ℝ} (hx : zoom o r t x ∈ i.domain)
    (χ : C2 → ℝ) (v : C2) (a : SmoothPotentialTriple) :
    dCost χ v (chartTriple i o r t a) x ≤ derivMass i o r t χ v a x := by
  have db := (chartTriple_smooth a hx).differentiableAt (by simp)
  unfold derivMass dCost
  rw [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pi_sq_le
  intro j
  have e : ‖fderiv ℝ (scaledExact i o r t (a.val j)) x v‖^2 =
      ‖fderiv ℝ (chartTriple i o r t a) x v j‖^2 := by
    change ‖fderiv ℝ (fun z => chartTriple i o r t a z j) x v‖^2 = _
    rw [fderiv_apply db]
    rfl
  rw [←e]
  exact Finset.single_le_sum (f:=fun k => ‖fderiv ℝ (scaledExact i o r t (a.val k)) x v‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem SolvesBalanceStep.cost_sum {M : IndependentMarking} {g : GaugeMetric} {A : Mat}
    {a b : SmoothPotentialTriple} (eq : M.SolvesBalanceStep g A a b)
    {p : Labels} (hn : A * intersection p * Aᵀ = 1)
    (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {x : C2} (hx : x ∈ M.zoomDomain i o r t) (χ : C2 → ℝ) (v : C2)
    {W : ℝ} (hw : ‖chartTriple i o r t a x‖^2 ≤ W) :
    (∑ j, pairedCost (M.scaledRows i o r t) χ v (scaledExact i o r t (b.val j)) x) ≤
      M.dataMass i o r t χ v A b x +
        6 * crossBound^2 * W * derivMass i o r t χ v a x := by
  let B := chartTriple i o r t a
  let Z := fun j => scaledExact i o r t (b.val j)
  let P := M.scaledRows i o r t
  let J := derivMass i o r t χ v a x
  have d : zoom o r t x ∈ i.domain := i.chart_target ▸ hx.1
  have hc : ‖B x‖^2 * dCost χ v B x ≤ W * J :=
    mul_le_mul hw (derivMass_majorizes d χ v a) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ((sq_nonneg _).trans hw)
  have le (j) (_ : j ∈ (Finset.univ : Finset (Fin 3))) :
      pairedCost P χ v (Z j) x ≤
      (2 * dCost χ v (M.zoomSeed i o r t A j) x + ‖Z j x‖^2) + 2*crossBound^2*W*J := by
    have l := eq.differentiated hn i o hr ht j hx v
    change rowCost P (Z j) v x ≤ 2 * ‖fderiv ℝ (M.zoomSeed i o r t A j) x v‖^2 +
      2 * crossBound^2 * ‖B x‖^2 * ‖fderiv ℝ B x v‖^2 + ‖Z j x‖^2 at l
    unfold rowCost at l
    unfold pairedCost dCost
    have u := mul_le_mul_of_nonneg_left hc (sq_nonneg crossBound)
    unfold dCost at u
    linarith only [mul_le_mul_of_nonneg_left l (sq_nonneg (χ x)),u]
  have sum := Finset.sum_le_sum le
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at sum
  exact sum.trans_eq (congrArg (fun z => M.dataMass i o r t χ v A b x + z)
    (show 3 * (2*crossBound^2*W*J) = 6*crossBound^2*W*J by ring))

end Ricci5.Kummer.Forms.IndependentMarking
