import Ricci5.KummerPairedBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Inversion preserves the paired Hölder estimates. First compare
the metric at two points to control each inverse separately, then
compare the two metrics at the same point. -/
noncomputable section
open Set
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric

def inv0Cost (K : ℝ) := K + 16*K^3
def invCost (K : ℝ) := inv0Cost K + 64*(inv0Cost K)^2*K

variable {K : ℝ}

theorem inv0Cost_nonneg (hK : 0 ≤ K) : 0 ≤ inv0Cost K := by
  unfold inv0Cost
  positivity

theorem invCost_nonneg (hK : 0 ≤ K) : 0 ≤ invCost K := by
  have h := inv0Cost_nonneg hK
  unfold invCost
  positivity

private theorem inverse_entry_sub {A B : CoordinateMatrix 4} (ha : A.PosDef) (hb : B.PosDef)
    (i k : I) :
    A⁻¹ i k - B⁻¹ i k = ∑ j, ∑ l, A⁻¹ i l * (B l j - A l j) * B⁻¹ j k := by
  have ua := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ha.det_pos.ne')
  have ub := B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hb.det_pos.ne')
  change (A⁻¹ - B⁻¹) i k = _
  rw [Matrix.inv_sub_inv (iff_of_true ua ub)]
  simp only [Matrix.mul_apply,Matrix.sub_apply,Finset.sum_mul]

private theorem four_scaled_sum {s M : ℝ} {f : I → ℝ} (hs : 0 ≤ s)
    (h : ∀ i, s * |f i| ≤ M) : s * |∑ i, f i| ≤ 4*M := by
  simpa only [sub_zero,Finset.sum_const_zero] using
    four_sum_osc (f:=f) (b:=fun _ => 0) (B:=M) hs (fun i => by simpa only [sub_zero] using h i)

variable {m n : MetricField} {S : Set E} {t α ε : ℝ}

private theorem inverse_box (ht : 0 ≤ t) (reg : ∀ x ∈ S, RegularAt m x)
    (sup : ∀ x ∈ S, ∀ i k : I, |(m x)⁻¹ i k| ≤ K)
    (entry : ∀ i k, Box S t α (fun x => m x i k) K) (i k : I) :
    Box S t α (fun x => (m x)⁻¹ i k) (inv0Cost K) := by
  have hK := (entry i k).nonneg
  have base : K ≤ inv0Cost K := le_add_of_nonneg_right (by positivity)
  refine ⟨inv0Cost_nonneg hK,fun x hx => (sup x hx i k).trans base,?_⟩
  intro x hx y hy
  rw [inverse_entry_sub (reg x hx).at_point (reg y hy).at_point]
  have hp := Real.rpow_nonneg ht α
  have hd := Real.rpow_nonneg (norm_nonneg (x-y)) α
  have term (j l : I) :
      t^α * |(m x)⁻¹ i l * (m y l j - m x l j) * (m y)⁻¹ j k| ≤ K^3 * ‖x-y‖^α := by
    have b := mul_le_mul (sup x hx i l) ((entry l j).osc x hx y hy)
      (mul_nonneg hp (abs_nonneg _)) hK
    have d := mul_le_mul b (sup y hy j k) (abs_nonneg _) (mul_nonneg hK (mul_nonneg hK hd))
    rw [abs_mul,abs_mul,abs_sub_comm]
    calc
      _ = |(m x)⁻¹ i l| * (t^α * |m x l j - m y l j|) * |(m y)⁻¹ j k| := by ring
      _ ≤ _ := d.trans_eq (by ring)
  have sum := four_scaled_sum hp (fun j => four_scaled_sum hp (term j))
  apply sum.trans
  rw [show 4 * (4 * (K^3 * ‖x-y‖^α)) = 16*K^3 * ‖x-y‖^α by ring]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) hd

theorem MetricPair.inverse (h : MetricPair m n S t α ε K) (i k : I) :
    PairedBox S t α ε (fun x => (m x)⁻¹ i k) (fun x => (n x)⁻¹ i k) (invCost K) := by
  have left := inverse_box h.scale h.regLeft h.inverseLeft (fun a b => (h.value a b).left)
  have right := inverse_box h.scale h.regRight h.inverseRight (fun a b => (h.value a b).right)
  have hK := h.nonneg
  have hL := inv0Cost_nonneg hK
  have inc : inv0Cost K ≤ invCost K := le_add_of_nonneg_right (by positivity)
  refine ⟨(left i k).mono inc,(right i k).mono inc,?_⟩
  have prod (j l : I) := ((left i l).mul (h.value l j).symm.diff h.scale).mul (right j k) h.scale
  have sum := Box.sum (fun j => Box.sum (prod j) h.scale) h.scale
  have bound : 4 * (4 * (2 * (2 * inv0Cost K * (K*ε)) * inv0Cost K)) ≤ invCost K * ε := by
    calc
      _ = (64 * (inv0Cost K)^2 * K) * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL) h.small
  apply (sum.mono bound).of_eqOn
  intro x hx
  exact (inverse_entry_sub (h.regLeft x hx).at_point (h.regRight x hx).at_point i k).symm

end Ricci5.Kummer.Schauder.SecondOrder
