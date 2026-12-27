import Ricci5.KummerA3Strong
import Ricci5.KummerA3Operator
import Ricci5.CapReflectedRigidity

/-! # Hilbert-valued heat flow of a decaying difference on a general core -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open MeasureTheory CapHeat
open Ricci5.CapMoments
namespace Core
variable {N : Type*} [MeasurableSpace N]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MetricSpace N] [BorelSpace N] [SecondCountableTopology N]
variable {a : End N} {T t c : ℝ}
variable {M : Operator a E}

structure PowerHeat (M : Operator a E) (c T : ℝ) where
  W : PowerField a E T
  time : PowerField a E T
  axial : PowerField a E T
  axial₂ : PowerField a E T
  dt : ∀ t≤T, ∀ z x, HasDerivWithinAt (fun r => W.val r z x) (time.val t z x) (Iic T) t
  dz : ∀ t≤T, ∀ z x, HasDerivAt (fun r => W.val t r x) (axial.val t z x) z
  dzz : ∀ t≤T, ∀ z x, HasDerivAt (fun r => axial.val t r x) (axial₂.val t z x) z
  slice : ∀ t≤T, ∀ z, HeatSlice M c (W.val t z) (time.val t z) (axial₂.val t z)

namespace PowerHeat

omit [BorelSpace N] [SecondCountableTopology N] in
theorem joint (w : PowerHeat M c T) (x : N) :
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

theorem graph (w : PowerHeat M c T) (ht : t≤T) (z : ℝ) :
    Graph (a:=a) M.L (w.W.past w.time t z) (w.time.asLp t z-c • w.axial₂.asLp t z) := by
  rw [PowerField.past_eq _ _ ht]
  exact (w.slice t ht z).graph (w.W.rep ht z) (w.time.rep ht z) (w.axial₂.rep ht z)

def heat (w : PowerHeat M c T) : HeatField M.L c T where
  value := w.W.past w.time
  time := w.time.asLp
  axial := w.axial.asLp
  axial₂ := w.axial₂.asLp
  continuous := (w.W.strong_cont w.joint).congr fun _ m => w.W.past_eq w.time m.1 _
  dt _ ht z := w.W.past_deriv w.time w.dt ht z
  dz t ht z := by
    rw [show w.W.past w.time t=w.W.asLp t from funext (w.W.past_eq w.time ht)]
    exact w.W.strong_axial w.axial w.dz ht z
  dzz _ ht z := w.axial.strong_axial w.axial₂ w.dzz ht z
  inDomain _ ht z := (w.graph ht z).mem
  equation _ ht z := by rw [(w.graph ht z).action]; abel

theorem value_eq (w : PowerHeat M c T) (ht : t≤T) (z) :
    w.heat.value t z=w.W.asLp t z := w.W.past_eq w.time ht z

theorem bound (w : PowerHeat M c T) (ht : t≤T) (z) :
    w.heat.energy t z≤w.W.bound := by
  rw [HeatField.energy,w.value_eq ht]
  exact w.W.norm_bound ht z

end PowerHeat

variable [a.μ.IsOpenPosMeasure]
theorem PowerHeat.rigid (u : PowerHeat M c T) (hc : 0<c) (ht : t≤T) (z y : ℝ) :
    u.W.val t z=u.W.val T y := by
  apply Measure.eq_of_ae_eq (μ:=a.μ) _ (u.W.continuous t ht z)
    (u.W.continuous T le_rfl y)
  have e := u.heat.reflected_rigidity hc (fun _ h => u.bound h) ht z y
  rw [u.value_eq ht,u.value_eq le_rfl] at e
  have r := u.W.rep ht z
  rw [e] at r
  exact r.trans (u.W.rep le_rfl y).symm

end Core
end Ricci5.Kummer.MovingCap
