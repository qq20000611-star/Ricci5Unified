import Ricci5.KummerA6Partition

/-! # Young integration for two Banach-valued paths and a continuous bilinear pairing -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Young
open Sewing
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a b x y z γ β C D : ℝ} {f : ℝ → E} {g : ℝ → F}

structure Path (a b γ C : ℝ) (f : ℝ → E) : Prop where
  pos : 0 < γ
  nn : 0 ≤ C
  inc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖f y - f x‖ ≤ C*|y-x|^γ

omit [NormedSpace ℝ E] in
theorem Path.cont (h : Path a b γ C f) : ContinuousOn f (Icc a b) := by
  intro x hx
  have i : Tendsto (fun y : ℝ => y) (𝓝[Icc a b] x) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have z := (((i.sub_const x).abs).rpow_const (Or.inr h.pos.le)).const_mul C
  rw [sub_self,abs_zero,Real.zero_rpow h.pos.ne',mul_zero] at z
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (eventually_mem_nhdsWithin.mono fun y hy => (dist_eq_norm _ _).trans_le (h.inc _ hx y hy)) z

omit [NormedSpace ℝ E] in
theorem Path.on (h : Path a b γ C f) (k : Sewing.Sub a b x y) :
    ‖f y-f x‖ ≤ C*(y-x)^γ := by
  simpa only [abs_of_nonneg (sub_nonneg.mpr k.order)] using h.inc _ k.first _ k.last

omit [NormedSpace ℝ E] in
theorem Path.part (h : Path a b γ C f) (k : Sewing.Sub a b x y)
    (u : z ∈ Icc x y) : ‖f z - f x‖ ≤ C*(y-x)^γ :=
  (h.on ⟨k.left,u.1,u.2.trans k.right⟩).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sub_nonneg.mpr u.1) (sub_le_sub u.2 le_rfl) h.pos.le) h.nn)

variable (B : E →L[ℝ] F →L[ℝ] G)
def increment (f : ℝ → E) (g : ℝ → F) (x y : ℝ) := B (f x) (g y-g x)
def integral (f : ℝ → E) (g : ℝ → F) := value (increment B f g)

theorem control (h : Path a b γ C f) (k : Path a b β D g) (p : 1 < γ+β) :
    Control (increment B f g) a b (‖B‖*C*D) (γ+β) := by
  have r := h.nn
  have s := k.nn
  refine ⟨p,by positivity,?_⟩
  intro u v i w e
  have eq : increment B f g u v - (increment B f g u w + increment B f g w v) =
      B (f u - f w) (g v-g w) := by
    simp only [increment,map_sub,sub_apply]
    abel
  rw [dist_eq_norm,eq]
  have d := h.part i e
  rw [norm_sub_rev] at d
  have j := (k.on ⟨i.left.trans e.1,e.2,i.right⟩).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sub_nonneg.mpr e.2) (sub_le_sub le_rfl e.1) k.pos.le) k.nn)
  have t := sub_nonneg.mpr i.order
  refine ((B.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left d (norm_nonneg B))
    j (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [Real.rpow_add' t (zero_lt_one.trans p).ne']
  ring

theorem continuous (h : Path a b γ C f) (k : Path a b β D g) :
    ContinuousOn (Function.uncurry (increment B f g)) (Icc a b ×ˢ Icc a b) := by
  have v : ContinuousOn (fun u : ℝ × ℝ => f u.1) (Icc a b ×ˢ Icc a b) :=
    h.cont.comp continuous_fst.continuousOn fun _ i => i.1
  have x : ContinuousOn (fun u : ℝ × ℝ => g u.1) (Icc a b ×ˢ Icc a b) :=
    k.cont.comp continuous_fst.continuousOn fun _ i => i.1
  have y : ContinuousOn (fun u : ℝ × ℝ => g u.2) (Icc a b ×ˢ Icc a b) :=
    k.cont.comp continuous_snd.continuousOn fun _ i => i.2
  exact (B.continuous.comp_continuousOn v).clm_apply (y.sub x)

end Young

end Ricci5.A6
