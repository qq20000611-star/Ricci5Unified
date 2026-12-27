import Ricci5.KummerB3ODE
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Time change with derivative c₀ on the open strip -/
noncomputable section
open Set Real MeasureTheory intervalIntegral Topology
namespace Ricci5.Kummer.Projection

structure Clock where
  U : ℝ
  T : ℝ
  c : ℝ → ℝ
  m : ℝ
  M : ℝ
  time : U < T
  pos : 0 < m
  cont : ContinuousOn c (Ioo U T)
  range : ∀ x ∈ Ioo U T, c x ∈ Icc m M

namespace Clock
variable (b : Clock) {s t : ℝ}

def rate (t : ℝ) := if t ∈ Ioo b.U b.T then b.c t else 0
def τ (t : ℝ) := -(∫ x in t..b.T, b.rate x)
def inverse := Function.invFunOn b.τ (Icc b.U b.T)
theorem terminal : b.τ b.T = 0 := by simp [τ]
theorem upper : 0 < b.M := by
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr b.time
  exact (b.pos.trans_le (b.range x hx).1).trans_le (b.range x hx).2

theorem rate_cont : ContinuousOn b.rate (Ioo b.U b.T) :=
  b.cont.congr (fun _ ht => by simp [rate,ht])
theorem rate_int : IntervalIntegrable b.rate volume b.U b.T := by
  apply integrable_bounded_open (K := b.M) b.time.le b.rate_cont
  intro x _
  unfold rate
  split
  · have h := b.range x ‹_›
    rw [abs_of_pos (b.pos.trans_le h.1)]; exact h.2
  · simpa using b.upper.le

theorem continuous : ContinuousOn b.τ (Icc b.U b.T) :=
  (continuous_primitive b.time.le b.rate_int).neg

theorem derivative (ht : t ∈ Ioo b.U b.T) : HasDerivAt b.τ (b.c t) t := by
  have h := integral_hasDerivAt_left (restrict_tail (Ioo_subset_Icc_self ht) b.rate_int)
    (b.rate_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (b.rate_cont.continuousAt (isOpen_Ioo.mem_nhds ht))
  have k := h.neg
  rw [neg_neg,show b.rate t = b.c t by simp [rate,ht]] at k
  exact k

theorem comparison (hs : s ∈ Icc b.U b.T) (ht : t ∈ Icc b.U b.T) (hst : s ≤ t) :
    b.m*(t-s) ≤ b.τ t-b.τ s ∧ b.τ t-b.τ s ≤ b.M*(t-s) := by
  rcases hst.eq_or_lt with rfl|h
  · simp
  have incl : Ioo s t ⊆ Ioo b.U b.T := Ioo_subset_Ioo hs.1 ht.2
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope b.τ b.c h
    (b.continuous.mono (Icc_subset_Icc hs.1 ht.2)) (fun _ hy => b.derivative (incl hy))
  have he' := b.range x (incl hx)
  rw [he] at he'
  exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mp he'.1,(div_le_iff₀ (sub_pos.mpr h)).mp he'.2⟩

theorem strict : StrictMonoOn b.τ (Icc b.U b.T) := by
  intro s hs t ht h
  exact sub_pos.mp ((mul_pos b.pos (sub_pos.mpr h)).trans_le (b.comparison hs ht h.le).1)

theorem time' : b.τ b.U < b.τ b.T :=
  b.strict (left_mem_Icc.mpr b.time.le) (right_mem_Icc.mpr b.time.le) b.time

theorem from_to (ht : t ∈ Icc b.U b.T) : b.inverse (b.τ t) = t :=
  b.strict.injOn.leftInvOn_invFunOn ht

theorem to_from (hs : s ∈ Icc (b.τ b.U) (b.τ b.T)) :
    b.inverse s ∈ Icc b.U b.T ∧ b.τ (b.inverse s) = s := by
  obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc b.time.le b.continuous hs
  rw [b.from_to hx]
  exact ⟨hx,rfl⟩

theorem open_mem (hs : s ∈ Ioo (b.τ b.U) (b.τ b.T)) :
    b.inverse s ∈ Ioo b.U b.T := by
  obtain ⟨h,k⟩ := b.to_from (Ioo_subset_Icc_self hs)
  refine ⟨h.1.lt_of_ne ?_,h.2.lt_of_ne ?_⟩
  · intro he
    rw [← he] at k; exact hs.1.ne k
  · intro he
    rw [he] at k; exact hs.2.ne k.symm

theorem inverse_cont : ContinuousOn b.inverse (Icc (b.τ b.U) (b.τ b.T)) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  refine ⟨b.m*ε,mul_pos b.pos he,?_⟩
  intro y hy h
  obtain ⟨u,i⟩ := b.to_from hx
  obtain ⟨v,j⟩ := b.to_from hy
  rw [Real.dist_eq] at h ⊢
  rcases le_total (b.inverse x) (b.inverse y) with p|p
  · rw [abs_of_nonneg (sub_nonneg.mpr p)]
    have k := (b.comparison u v p).1
    rw [j,i] at k
    exact (mul_lt_mul_iff_right₀ b.pos).mp (k.trans_lt ((le_abs_self _).trans_lt h))
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr p)]
    have k := (b.comparison v u p).1
    rw [j,i] at k
    rw [abs_sub_comm] at h
    exact (mul_lt_mul_iff_right₀ b.pos).mp (k.trans_lt ((le_abs_self _).trans_lt h))

theorem inverse_derivative (hs : s ∈ Ioo (b.τ b.U) (b.τ b.T)) :
    HasDerivAt b.inverse (b.c (b.inverse s))⁻¹ s := by
  have h := b.open_mem hs
  have k := isOpen_Ioo.mem_nhds hs
  apply HasDerivAt.of_local_left_inverse
    (b.inverse_cont.continuousAt (Filter.mem_of_superset k Ioo_subset_Icc_self))
    (b.derivative h) (b.pos.trans_le (b.range _ h).1).ne'
  filter_upwards [k] with x hx using (b.to_from (Ioo_subset_Icc_self hx)).2

theorem radii (z : ℝ) (ht : t ∈ Icc b.U b.T) :
    min 1 b.m * (radius b.T (z,t))^2 ≤ (radius (b.τ b.T) (z,b.τ t))^2 ∧
    (radius (b.τ b.T) (z,b.τ t))^2 ≤ max 1 b.M * (radius b.T (z,t))^2 := by
  have hh := right_mem_Icc.mpr b.time.le
  have h := b.comparison ht hh ht.2
  have h' := b.strict.monotoneOn ht hh ht.2
  rw [radius_sq (x := (z,t)) ht.2,radius_sq (x := (z,b.τ t)) h']
  simp only [mul_add]
  exact ⟨add_le_add (mul_le_of_le_one_left (sq_nonneg z) (min_le_left _ _))
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr ht.2)).trans h.1),
    add_le_add (le_mul_of_one_le_left (sq_nonneg z) (le_max_left _ _))
      (h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr ht.2)))⟩

end Clock
end Ricci5.Kummer.Projection
