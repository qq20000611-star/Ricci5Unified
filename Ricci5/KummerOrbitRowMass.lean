import Ricci5.KummerOrbitBackgroundMixed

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

set_option synthInstance.maxHeartbeats 500000
local instance instRowMassTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {W : Resolved → ℝ} {f : Resolved → E} {g : Resolved → F} {B C : ℝ}

def RowMass (W : Resolved → ℝ) (f : Resolved → E) (B : ℝ) : Prop :=
  ∃ h : Resolved → ℝ, (∀ y, ‖f y‖^2 ≤ h y) ∧ Integrable h flatMeasure ∧
    (∫ y, W y * h y ∂flatMeasure) ≤ B

theorem RowMass.mono (h : RowMass W f B) (le : B ≤ C) : RowMass W f C := by
  obtain ⟨h,a,i,b⟩ := h
  exact ⟨h,a,i,b.trans le⟩

theorem RowMass.dom (h : RowMass W f B) (le : ∀ y, ‖g y‖ ≤ ‖f y‖) : RowMass W g B := by
  obtain ⟨h,a,i,b⟩ := h
  exact ⟨h,fun y => (pow_le_pow_left₀ (norm_nonneg _) (le y) 2).trans (a y),i,b⟩

theorem RowMass.mul_bound (h : RowMass W f B) (K : ℝ) (le : ∀ y, ‖g y‖ ≤ K*‖f y‖) :
    RowMass W g (K^2*B) := by
  obtain ⟨h,a,i,b⟩ := h
  refine ⟨fun y => K^2*h y,?_,i.const_mul _,?_⟩
  · intro y
    exact (pow_le_pow_left₀ (norm_nonneg _) (le y) 2).trans
      ((mul_pow _ _ _).le.trans (mul_le_mul_of_nonneg_left (a y) (sq_nonneg K)))
  simp only [mul_left_comm (W _) (K^2),integral_const_mul]
  exact mul_le_mul_of_nonneg_left b (sq_nonneg K)

theorem row_weighted_integrable (wc : Continuous W) {h : Resolved → ℝ}
    (i : Integrable h flatMeasure) : Integrable (fun y => W y * h y) flatMeasure := by
  obtain ⟨_,bc⟩ := isCompact_univ.exists_bound_of_continuousOn wc.continuousOn
  exact i.bdd_mul wc.aestronglyMeasurable (ae_of_all _ fun y => bc y (mem_univ y))

theorem RowMass.add {g : Resolved → E} (h : RowMass W f B) (k : RowMass W g C)
    (wc : Continuous W) : RowMass W (fun y => f y + g y) (2*(B+C)) := by
  obtain ⟨h,a,i,b⟩ := h
  obtain ⟨k,d,t,e⟩ := k
  refine ⟨fun y => 2*(h y+k y),?_,(i.add t).const_mul _,?_⟩
  · intro y
    have z := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f y) (g y)) 2
    nlinarith only [z,a y,d y,sq_nonneg (‖f y‖-‖g y‖)]
  simp only [mul_left_comm (W _) (2:ℝ),mul_add (W _),integral_const_mul]
  rw [integral_add (row_weighted_integrable wc i) (row_weighted_integrable wc t)]
  exact mul_le_mul_of_nonneg_left (add_le_add b e) (by norm_num)

theorem rowMass_zero (W : Resolved → ℝ) : RowMass W (fun _ => (0:E)) 0 :=
  ⟨0,by simp,integrable_zero _ _ _,by simp⟩

def rowTransfer (D : ℝ) := 180*criticalRate D + 2304/7

theorem rowTransfer_pos {D : ℝ} (hd : 1 ≤ D) : 0 < rowTransfer D := by
  have h := criticalRate_pos hd
  unfold rowTransfer
  positivity

theorem PointwiseSolution.row_chart_energy {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    {R k D K q E H : ℝ} {u v : OrbitSeq} {A : Mat}
    (sol : M.PointwiseSolution A (R^8) K q E H u)
    (r : M.Realizes p s) (det : M.densityClose) (hn : A * intersection p * Aᵀ = 1)
    (hr : 0 < R) (hk : 0 < k) (hd : 1 ≤ D) (reg : M.ShiftRegion k (D*R^8) R)
    (sm : |K*gain (R^8)| ≤ 1/8) (tiny : criticalRate D * (K*gain (R^8))^2 ≤ 1/4)
    (h : RowBounded M v) {b : Resolved → ModeSite}
    (cover : ∀ y, y ∈ (b y).region ∧ (b y).active M)
    {g : Resolved → ℝ} (gi : Integrable g flatMeasure)
    (bd : ∀ y i, ‖(b y).linearRow M A u v ((b y).coord y) i‖^2 ≤ g y) :
    (∫ y, rowWeight D k R y * M.variationDensity v y ∂flatMeasure) ≤
      rowTransfer D * ∫ y, rowWeight D k R y * g y ∂flatMeasure := by
  have a := sol.critical_chart r det hn hr hk hd reg sm tiny h cover gi bd
  have e := sol.chart_coercive r det hn (pow_pos hr 8) sm h cover gi bd
  have vi := (h.integral r det).2.1
  have wi := (h.critical r det hr hk hd reg).1
  have cp := criticalRate_pos hd
  have tp := exteriorRate_nonneg hr hk hd
  have t : exteriorRate D k R * (∫ y, g y ∂flatMeasure) ≤
      ∫ y, rowWeight D k R y * g y ∂flatMeasure := by
    rw [←integral_const_mul]
    exact integral_mono (gi.const_mul _) (row_weighted_integrable (rowWeight_cont D k hr) gi)
      (fun y => mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
        (mul_nonneg cp.le (criticalWeight_pos (pow_pos hr 8) y).le)) ((sq_nonneg _).trans (bd y 0)))
  conv_lhs =>
    simp only [rowWeight,add_mul,mul_assoc]
  rw [integral_add (wi.const_mul _) (vi.const_mul _),integral_const_mul,integral_const_mul]
  unfold rowTransfer
  linarith only [mul_le_mul_of_nonneg_left a cp.le,mul_le_mul_of_nonneg_left e tp,t]

end Ricci5.Kummer.Forms.IndependentMarking
