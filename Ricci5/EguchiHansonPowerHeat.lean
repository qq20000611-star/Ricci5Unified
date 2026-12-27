import Ricci5.EguchiHansonPowerDerivative
import Ricci5.EguchiHansonHeatGraph

/-! From pointwise differentiated heat equations and decay to classical
Hilbert-valued heat fields. Joint continuity follows from the two
first derivative bounds. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}

structure PowerHeat (ha : 0<a) (c T : ℝ) where
  W : PowerField a T
  time : PowerField a T
  axial : PowerField a T
  axial₂ : PowerField a T
  dt : ∀ t≤T, ∀ z x, HasDerivWithinAt (fun r => W.val r z x) (time.val t z x) (Iic T) t
  dz : ∀ t≤T, ∀ z x, HasDerivAt (fun r => W.val t r x) (axial.val t z x) z
  dzz : ∀ t≤T, ∀ z x, HasDerivAt (fun r => axial.val t r x) (axial₂.val t z x) z
  slice : ∀ t≤T, ∀ z, HeatSlice ha c (W.val t z) (time.val t z) (axial₂.val t z)

namespace PowerHeat

theorem joint (w : PowerHeat ha c T) (x : OpenChart) :
    ContinuousOn (fun p : ℝ × ℝ => w.W.val p.1 p.2 x) (Iic T ×ˢ univ) := by
  intro p m
  let A := envelope a w.time.σ w.time.C x
  let B := envelope a w.axial.σ w.axial.C x
  let g := fun q : ℝ × ℝ => A*‖q.1-p.1‖+B*‖q.2-p.2‖
  have c : Continuous g := by unfold g; fun_prop
  have e : g p=0 := by simp [g]
  unfold ContinuousWithinAt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have l := c.continuousWithinAt (x:=p) (s:=Iic T ×ˢ (univ : Set ℝ)) |>.tendsto
  rw [e] at l
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [self_mem_nhdsWithin] with q h
  have t : ‖w.W.val q.1 q.2 x-w.W.val p.1 q.2 x‖≤A*‖q.1-p.1‖ :=
    (convex_Iic T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=fun t => w.W.val t q.2 x) (f':=fun t => w.time.val t q.2 x)
      (fun t u => w.dt t u q.2 x) (fun t u => w.time.decay t u q.2 x) m.1 h.1
  have z : ‖w.W.val p.1 q.2 x-w.W.val p.1 p.2 x‖≤B*‖q.2-p.2‖ :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=fun z => w.W.val p.1 z x) (f':=fun z => w.axial.val p.1 z x)
      (fun z _ => (w.dz p.1 m.1 z x).hasDerivWithinAt)
      (fun z _ => w.axial.decay p.1 m.1 z x) (mem_univ p.2) (mem_univ q.2)
  have tt := dist_triangle (w.W.val q.1 q.2 x) (w.W.val p.1 q.2 x) (w.W.val p.1 p.2 x)
  simp only [dist_eq_norm] at tt
  exact tt.trans (add_le_add t z)

theorem graph (w : PowerHeat ha c T) (ht : t≤T) (z : ℝ) :
    FibreGraph (w.W.past w.time ha t z) (w.time.asLp ha t z-c • w.axial₂.asLp ha t z)
      (projected (sliceMatrix ha (w.W.val t z))) := by
  rw [PowerField.past_eq _ _ _ ht]
  exact (w.slice t ht z).graph (w.W.rep ha ht z) (w.time.rep ha ht z) (w.axial₂.rep ha ht z)

def heat (w : PowerHeat ha c T) : HeatField (tensorOperator ha) c T where
  value := w.W.past w.time ha
  time := w.time.asLp ha
  axial := w.axial.asLp ha
  axial₂ := w.axial₂.asLp ha
  continuous := (w.W.strong_cont ha w.joint).congr fun _ m => w.W.past_eq w.time ha m.1 _
  dt _ ht z := w.W.past_deriv w.time ha w.dt ht z
  dz t ht z := by
    rw [show w.W.past w.time ha t=w.W.asLp ha t from funext (w.W.past_eq w.time ha ht)]
    exact w.W.strong_axial w.axial ha w.dz ht z
  dzz _ ht z := w.axial.strong_axial w.axial₂ ha w.dzz ht z
  inDomain _ ht z := (w.graph ht z).mem
  equation _ ht z := by rw [(w.graph ht z).action]; abel

theorem value_eq (w : PowerHeat ha c T) (ht : t≤T) (z) :
    w.heat.value t z=w.W.asLp ha t z := w.W.past_eq w.time ha ht z

theorem bound (w : PowerHeat ha c T) (ht : t≤T) (z) :
    w.heat.energy t z≤w.W.bound ha := by
  rw [HeatField.energy,w.value_eq ht]
  exact w.W.norm_bound ha ht z

end PowerHeat

end Ricci5.EguchiHanson.Link
