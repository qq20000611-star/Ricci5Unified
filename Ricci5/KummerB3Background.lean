import Ricci5.KummerB3Split

/-! # Uniform bounds on the product connection difference -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor

variable {Ω : Type*} {p : ScaleDomain Ω} {m : Ω → Slice}


structure Background (p : ScaleDomain Ω) (m : Ω → Slice) : Prop where
  inverse : ∀ i j, Est p 0 1 (fun x => (m x).b i j)
  metric : ∀ i j, Est p 0 1 (fun x => (m x).γ i j)
  lapse : Est p 0 1 (fun x => (m x).ℓ)
  lower : ∃ c > 0, ∀ x, c ≤ (m x).ℓ
  speed : ∀ i j, Est p 1 p.M (fun x => (m x).S i j)
  space : ∀ i j k : I, Est p 2 p.M (fun x => (m x).dS i.succ j k)
  axial : ∀ i j, Est p 2 p.N (fun x => (m x).dS 0 i j)
  time : ∀ i j, Est p 2 (fun x => (p.phase x)^2) (fun x => (m x).T i j)

theorem inverse_positive {f : Ω → ℝ} {z : Zone Ω} {a : ℝ}
    (h : Big z 1 f) (ha : 0 < a) (hf : ∀ i, a ≤ f i) : Big z 1 (fun i => (f i)⁻¹) := by
  obtain ⟨K,k⟩ := h
  have hp (i) := ha.trans_le (hf i)
  let C := max (max 1 a⁻¹) (K/a^2)
  have val (i) : |(f i)⁻¹| ≤ C := by
    rw [abs_of_pos (inv_pos.mpr (hp i))]
    exact ((one_div_le_one_div_of_le ha (hf i) |>.trans_eq (one_div a)).trans
      ((le_max_right _ _).trans (le_max_left _ _))) |>.trans' (one_div _).symm.le
  refine ⟨C,(le_max_left _ _).trans (le_max_left _ _),
    fun i => by simpa using val i,fun _ j _ => by simpa using val j,?_⟩
  intro i j g
  have hi := hp i
  have hj := hp j
  have hd := z.nn _ _ g
  have hk := k.nonneg
  have he := k.osc _ _ g
  rw [Pi.one_apply,mul_one] at he ⊢
  rw [show (f i)⁻¹-(f j)⁻¹=(f j-f i)/(f i*f j) by field_simp,abs_div,
    abs_of_pos (mul_pos hi hj),abs_sub_comm]
  calc
    _ ≤ K*z.d i j/a^2 := by
      rw [sq]
      gcongr
      · exact hf _
      · exact hf _
    _ = K/a^2*z.d i j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hd

namespace Background
variable (h : Background p m)
include h

theorem c : Est p 0 1 (fun x => (m x).c) := by
  obtain ⟨a,ha,k⟩ := h.lower
  apply Est.of_big
  have e := inverse_positive h.lapse.big ha k
  exact (e.left e).congr fun i => by rw [Slice.c,one_div,← inv_pow,sq]

theorem base : MatBig p.z 1 (fun x => (m x).base) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Slice.base,block_00,
    block_0,block_1,block_H,sq]
  · exact (h.lapse.left h.lapse).big
  · exact Big.const _ _
  · exact Big.const _ _
  · exact (h.metric _ _).big

theorem dual : MatBig p.z 1 (fun x => (m x).dual) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Slice.dual,block_00,
    block_0,block_1,block_H]
  · exact h.c.big
  · exact Big.const _ _
  · exact Big.const _ _
  · exact (h.inverse _ _).big

theorem raised (i k : I) : Est p 1 p.M (fun x => (m x).raised i k) := by
  unfold Slice.raised
  simp only [mul_apply]
  apply Est.div_const
  apply Est.finite
  intro j
  exact (h.inverse k j).left (h.speed j i)

theorem lower_slot (i j : I) : Est p 1 p.M (fun x => (m x).lower i j) :=
  (h.c.left (h.speed i j)).neg.div_const _

theorem conn (i j k : D) : Est p 1 p.M (fun x => (m x).C i j k) := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp only [Slice.C,Slice.coefficients,Fin.cases_zero,Fin.cases_succ] <;>
    first | exact Est.zero p.M_nn | exact h.raised _ _ | exact h.lower_slot _ _

theorem variation (i j k : I) : Est p 2 p.M (fun x => (m x).variation i j k) := by
  unfold Slice.variation
  apply Est.div_const
  apply Est.finite
  intro l
  exact (h.inverse k l).left (((h.space i j l).add (h.space j i l)).sub (h.space l i j))

theorem mixed (i : I) (j k : D) : Est p 2 p.M (fun x => (m x).mixedEnd i j k) := by
  cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp only [Slice.mixedEnd,Fin.cases_zero,Fin.cases_succ] <;>
    first | exact Est.zero p.M_nn | exact h.variation _ _ _

end Background
end Ricci5.Kummer.Projection.Tensor
