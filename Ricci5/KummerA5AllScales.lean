import Ricci5.KummerA5BoxSource

/-! # A concentric estimate on every scale and the reduction back to backward cylinders -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def AllF (p : Params) (c : ℝ) (f : Fn) (A : ℝ) :=
  ∀ ⦃r⦄, 0 < r → Source (patch p c r) f p.α p.γ r A

variable {p : Params} {c M L A r h : ℝ} {f : Fn} {u y : Point} {U : Jet}

theorem distP_comm (u y) : distP u y = distP y u := by
  unfold distP; rw [abs_sub_comm y.1,abs_sub_comm y.2]

theorem LocalF.boxes (a : LocalF p c f p.γ L) (g : GlobalF p f M)
    (m : 0 ≤ M) (l : 0 ≤ L) : ∃ A, 0 < A ∧ AllF p c f A := by
  let B := L + M / p.R^p.γ
  have := p.radius.1
  have n : 0 ≤ B := by unfold B; positivity
  have v (u) (s : u ∈ p.strip) : |f u| ≤ B * p.ρ c u ^ p.γ := a.growth g m l s
  refine ⟨max 1 (max (B * 2^p.γ) (holderCost p M L B)),
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro r d
  constructor
  · apply (growth_box n p.γ_pos.le v d).mono
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  apply Osc.mono (M:=holderCost p M L B * r^(p.γ-p.α)) _
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
  intro u j y s h i b
  rcases le_total y.1 u.1 with x|x
  · exact local_osc a g m l n v d j s i b x
  rw [abs_sub_comm]
  rw [distP_comm] at b
  exact local_osc a g m l n v d s j i b x

theorem AllF.growth (a : AllF p c f A) : Grows p c f p.γ A := fun _ d => (a d).sup

theorem deg_nn (i : Slot) : 0 ≤ deg i := by cases i <;> norm_num [deg]
theorem deg_le (i : Slot) : deg i ≤ 2 := by cases i <;> norm_num [deg]

theorem full_half {α q : ℝ} {D : Set Point} (d : 0 < r) (m : 0 ≤ M)
    (e : 0 < α) (g : Full D U α q (2*r) M) : Full D U α q r (M * 2^q) := by
  have b (t : ℝ) (j : t ≤ q) : M * (2*r)^t ≤ M * 2^q * r^t := by
    rw [Real.mul_rpow (by norm_num) d.le,←mul_assoc]
    gcongr; norm_num
  have h := b (q-2-α) (by linarith)
  exact ⟨fun i => (g.sup i).mono (b _ (by linarith [deg_nn i])),g.hess.mono h,
    g.rate.mono h,g.tick.mono h⟩

theorem local_of_boxes {q : ℝ} (m : 0 ≤ M)
    (e : ∀ ⦃r⦄, 0 < r → r ≤ 2 → Full (patch p c r) U p.α q r M) :
    LocalU p c U q (M * 2^q) := by
  intro u j
  exact (full_half j.pos m p.holder.pos (e (by linarith [j.pos]) (by linarith [j.dup]))).restrict j.box

end Ricci5.Kummer.Terminal
