import Ricci5.KummerA6Subdivision

/-! # Additivity at an arbitrary point of the interval -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Sewing
variable {E : Type*} [NormedAddCommGroup E] {a b x y z q C D : ℝ}
  {A B : ℝ → ℝ → E}

def index (x y z : ℝ) (n : ℕ) := ⌊(z-x)/(y-x)*n⌋₊

theorem index_le (h : x < y) (t : z ∈ Icc x y) (n : ℕ) : index x y z n ≤ n :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity)
    ((div_le_one (sub_pos.mpr h)).mpr (sub_le_sub t.2 le_rfl)))

theorem approximate (h : x < y) (t : z ∈ Icc x y) :
    Tendsto (fun n : ℕ => grid n x y (index x y z n)) atTop (𝓝 z) := by
  let c := (z-x)/(y-x)
  have p := sub_pos.mpr h
  have cp : 0 ≤ c := div_nonneg (sub_nonneg.mpr t.1) p.le
  have r : Tendsto (fun n : ℕ => (y-x)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ r
  filter_upwards [eventually_gt_atTop 0] with n k
  have d : 0 < (y-x)/(n:ℝ) := by positivity
  have f : c*n*((y-x)/n) = z-x := by unfold c; field_simp
  have u := mul_le_mul_of_nonneg_right
    (Nat.floor_le (mul_nonneg cp (Nat.cast_nonneg n : (0:ℝ) ≤ n))) d.le
  have v := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (c*n)) d
  change dist (x+↑⌊c*n⌋₊*((y-x)/n)) z ≤ _
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [u,v,f,d]

variable [CompleteSpace E]

theorem Control.add (h : Control A a b C q)
    (c : ContinuousOn (Function.uncurry A) (Icc a b ×ˢ Icc a b))
    (k : Sub a b x y) (t : z ∈ Icc x y) :
    value A x y = value A x z + value A z y := by
  rcases k.order.eq_or_lt with e|e
  · have := le_antisymm t.2 (e ▸ t.1)
    subst z
    rw [h.diagonal k.last,add_zero]
  let f (n : ℕ) := grid n x y (index x y z n)
  have m : ∀ᶠ n in atTop, f n ∈ Icc x y := by
    filter_upwards [eventually_gt_atTop 0] with n i
    exact ⟨(start n x y).symm.trans_le (mono n k.order (Nat.zero_le _)),
      (mono n k.order (index_le e t n)).trans_eq (stop i x y)⟩
  have v := approximate e t
  have l := h.within (s:=fun _ => x) (t:=f) ⟨k.left,t.1,t.2.trans k.right⟩ c
    (m.mono fun _ w => ⟨k.left,w.1,w.2.trans k.right⟩) tendsto_const_nhds v
  have r := h.within (s:=f) (t:=fun _ => y) ⟨k.left.trans t.1,t.2,k.right⟩ c
    (m.mono fun _ w => ⟨k.left.trans w.1,w.2,k.right⟩) v tendsto_const_nhds
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (l.add r)
    ((eventually_gt_atTop 0).mono fun n i => h.cut_grid k i (index_le e t n))

end Sewing

end Ricci5.A6
