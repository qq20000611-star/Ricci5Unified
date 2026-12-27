import Ricci5.KummerBoxGradient
import Ricci5.KummerRoughConnectionBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Scaling a lower order term gives a full factor of the local radius,
even after differentiating the Hodge rows in the estimate. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder
open LocalMetric
namespace SecondOrder
local notation "D" => partialDeriv
open LocalMetric.ShiftedSlice Matrix
local notation "Γ" => christoffel
variable {m : MetricField} {v : E → E} {S : Set E} {α t L M r : ℝ}

variable {O : Set E} {o c : E} {R U A J η ε K δ : ℝ}

theorem shrink_loss (ht : 0<t) (htR : t≤R) (hR : R≤1) (hb : α<1)
    (hu : 0≤U) (hA : 0≤A) (hJ : 0≤J) (hL : 0≤L)
    (small : 256*loss L*R ≤ η) :
    (J+loss L*(64*(U+A)/t))/t^α ≤ (4*J+η*U+η*A)/t/(2*t)^(1+α) := by
  have hl : 0≤loss L := by unfold loss; positivity
  have pw : (2:ℝ)^(1+α)≤4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (show 1+α≤(2:ℝ) by linarith)).trans_eq (by norm_num)
  have q : t^2≤1 := pow_le_one₀ ht.le (htR.trans hR)
  have e := (mul_le_mul_of_nonneg_left htR (show 0≤256*loss L by positivity)).trans small
  have b : 4*J*t^2+(256*loss L*t)*(U+A) ≤ 4*J+η*U+η*A := by
    linarith [mul_le_mul_of_nonneg_right e (add_nonneg hu hA),mul_le_mul_of_nonneg_left q
      (show 0≤4*J by positivity)]
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _),le_div_iff₀ ht]
  rw [Real.mul_rpow (by norm_num) ht.le,Real.rpow_add ht,Real.rpow_one]
  calc
    _ = 2^(1+α)*(J*t^2+loss L*(64*(U+A))*t) := by
      have pn := (Real.rpow_pos_of_pos ht α).ne'
      field_simp
    _ ≤ 4*(J*t^2+loss L*(64*(U+A))*t) := mul_le_mul_of_nonneg_right pw (by positivity)
    _ ≤ _ := by linarith

theorem Box.holder {f : E → ℝ} (h : Box S t α f M) (ht : 0<t) :
    HolderOn f S α (M/t^α) := by
  intro x hx y hy
  rw [div_mul_eq_mul_div,le_div_iff₀' (Real.rpow_pos_of_pos ht _)]
  exact h.osc x hx y hy

structure RoughChart (m : MetricField) (v : E → E) (r : ℝ) (O : Set E)
    (o : E) (R α U J L : ℝ) : Prop where
  field : LocalField O o R U (entries v)
  regular : ∀ x∈closedBall o R, RegularAt m x
  connection : ConnectionBounds m r (closedBall o R) R α L
  forcing : ∀ j, Box (closedBall o R) R α (fun x => r * roughOne m v x j) J

theorem RoughChart.rows (h : RoughChart m v r O o R α U J L)
    (hR : R≤1) (ha : 0<α) (hb : α<1) (small : 256*loss L*R≤η) :
    RowControl (variation m r) (entries v) o R α (4*J+η*U) η := by
  intro A H c t fit j k
  have ht := fit.1
  have sub := inside_double fit
  have hL := (h.connection.inverse 0 0).nonneg
  have hJ := (h.forcing j).nonneg
  have hη : 0≤η := le_trans (by have := h.field.radius; unfold loss; positivity) small
  have hU := h.field.nonneg
  have hA := H.1
  have eq (x : E) (hx : x∈closedBall c (2*t)) := variable_rows (v:=v) (h.regular x (sub hx))
    (fun l => ((h.field.smooth l x (h.field.inside (sub hx))).contDiffAt
      (h.field.domain.mem_nhds (h.field.inside (sub hx)))).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))) r j k
  intro x hx y hy
  rw [eq x hx,eq y hy]
  by_cases hk : k=0
  · rw [if_pos hk,if_pos hk]
    have b := h.connection.restrict sub ht.le fit.radius ha.le
    have z := ((h.forcing j).restrict sub ht.le fit.radius ha.le).add
      (b.lower (v:=v) ht.le (h.field.boxes hR fit ha hb H) j) ht.le
    exact (z.holder ht x hx y hy).trans (mul_le_mul_of_nonneg_right
      (shrink_loss ht fit.radius hR hb hU hA hJ hL small) (Real.rpow_nonneg (norm_nonneg _) _))
  · rw [if_neg hk,if_neg hk,sub_zero,abs_zero]
    positivity

end SecondOrder
end Ricci5.Kummer.Schauder
