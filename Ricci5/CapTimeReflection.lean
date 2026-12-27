import Ricci5.CapHeatPrimitives

/-! Rigidity in time for bounded ancient trajectories on a symmetric
dissipative domain. Differentiating a reflected inner product uses the
operator only on the original trajectory, never on its derivative. -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.CapHeat
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {L : FibreOperator H} {c T t s : ℝ}

structure Trajectory (L : FibreOperator H) (T : ℝ) where
  value : ℝ → H
  velocity : ℝ → H
  dt : ∀ t≤T, HasDerivAt value (velocity t) t
  mem : ∀ t≤T, value t∈L.domain
  equation : ∀ t (ht : t≤T), velocity t=L.act ⟨value t,mem t ht⟩

namespace Trajectory

theorem midpoint (w : Trajectory L T) (hs : s≤T) (h : t≤s) :
    ⟪w.value t,w.value s⟫=‖w.value ((s+t)/2)‖^2 := by
  let f := fun x => ⟪w.value x,w.value (s+t-x)⟫
  have d (x : ℝ) (m : x∈Icc t s) : HasDerivAt f 0 x := by
    have l := m.2.trans hs
    have r : s+t-x≤T := by linarith [m.1]
    have g : HasDerivAt (fun y => w.value (s+t-y)) (-w.velocity (s+t-x)) x := by
      simpa [Function.comp_def] using (w.dt _ r).scomp x ((hasDerivAt_id' x).const_sub (s+t))
    have k := (w.dt x l).inner ℝ g
    rw [inner_neg_right,w.equation x l,w.equation _ r] at k
    have sym := L.symmetric ⟨w.value x,w.mem x l⟩ ⟨w.value (s+t-x),w.mem _ r⟩
    rw [sym] at k
    simpa only [add_neg_cancel,neg_add_cancel] using k
  have v := (convex_Icc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f) (f':=fun _ => 0) (C:=0) (fun x m => (d x m).hasDerivWithinAt)
    (fun _ _ => (norm_zero).le) (show t∈Icc t s from ⟨le_rfl,h⟩)
    (show (s+t)/2∈Icc t s from ⟨by linarith,by linarith⟩)
  rw [zero_mul] at v
  have e := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm v (norm_nonneg _)))
  simpa only [f,add_sub_cancel_right,show s+t-(s+t)/2=(s+t)/2 by ring,
    real_inner_self_eq_norm_sq] using e.symm

theorem decreasing (w : Trajectory L T) : AntitoneOn (fun r => ‖w.value r‖^2) (Iic T) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos
    (f':=fun r => 2*⟪w.value r,w.velocity r⟫) (convex_Iic _)
  · exact fun r m => (w.dt r m).norm_sq.continuousAt.continuousWithinAt
  · exact fun r m => (w.dt r (mem_Iic.mp (interior_subset m))).norm_sq.hasDerivWithinAt
  · intro r m
    have h : r≤T := mem_Iic.mp (interior_subset m)
    rw [w.equation r h]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (L.dissipative ⟨_,w.mem r h⟩)

theorem rigid (w : Trajectory L T) {B : ℝ} (b : ∀ r≤T, ‖w.value r‖^2≤B) (ht : t≤T) :
    w.value t=w.value T := by
  let A := (fun r => ‖w.value r‖^2) '' Iic T
  have bd : BddAbove A := ⟨B,by rintro _ ⟨x,h,rfl⟩; exact b x h⟩
  have top (s : ℝ) (m : s≤T) : ‖w.value s‖^2≤sSup A :=
    le_csSup bd ⟨s,m,rfl⟩
  have improve : sSup A≤(sSup A+‖w.value T‖^2)/2 := by
    refine csSup_le (show A.Nonempty from ⟨_,T,mem_Iic.mpr le_rfl,rfl⟩) ?_
    rintro _ ⟨r,m,rfl⟩
    have h : r≤T := m
    have mid := w.midpoint (s:=T) le_rfl (t:=2*r-T) (by linarith)
    rw [show (T+(2*r-T))/2=r by ring] at mid
    have n := sq_nonneg ‖w.value (2*r-T)-w.value T‖
    rw [norm_sub_sq_real] at n
    linarith only [top (2*r-T) (by linarith),mid,n]
  have mono : ‖w.value T‖^2≤‖w.value ((T+t)/2)‖^2 :=
    w.decreasing (mem_Iic.mpr (by linarith)) (mem_Iic.mpr le_rfl) (by linarith)
  have n : ‖w.value t-w.value T‖^2≤0 := by
    rw [norm_sub_sq_real,w.midpoint le_rfl ht]
    linarith only [mono,improve,top t ht]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [n]))

end Trajectory

end Ricci5.Kummer.CapHeat
