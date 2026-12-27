import Ricci5.KummerPatchDescent
import Ricci5.KummerPatchTransfer
import Ricci5.KummerConnectionPair
import Ricci5.KummerRoughPaired
import Ricci5.KummerMetricRows

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The change of the rough Laplacian on the whole weighted domain.
The overlap test is an identity between the two local expressions.
It contains no bound in the source norm. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

abbrev ChartMetrics := Resolved → SecondOrder.MetricField

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ s ε K : ℝ}
    {m : ChartMetrics}

def driftRows (P : BackgroundScale) (p : Resolved → SchauderPatch) (ν : ℝ)
    (m : ChartMetrics) (f : OneForm) : PatchRows :=
  fun y x => roughOne (m y) ((p y).read P ν f) x -
    roughOne ((p y).metric P) ((p y).read P ν f) x

def DriftCompatible (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (ν α δ : ℝ) (m : ChartMetrics) : Prop :=
  ∀ u : WeightedC2 P p ν α δ, FrameLaw P p (ν+2) δ (driftRows P p ν m (WeightedC2.toForm u))

def MetricControl (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (α s ε K : ℝ) (m : ChartMetrics) : Prop :=
  ∀ y, MetricPair (m y) ((p y).metric P) (closedBall (p y).center s) s α ε K

def driftCost (K : ℝ) := roughPairCost (connectionPairCost K)

theorem driftCost_nonneg (h : 0 ≤ K) : 0 ≤ driftCost K :=
  roughPairCost_nonneg (connectionPairCost_nonneg h)

namespace MetricControl

variable (h : MetricControl P p α s ε K m)
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (hs : 0 < s)

def linear (ν : ℝ) :
    WeightedC2 P p ν α δ →ₗ[ℝ] OneForm where
  toFun u := assemble valid hd (ν+2) (driftRows P p ν m (WeightedC2.toForm u))
  map_add' u v := by
    apply sub_eq_iff_eq_add.mp
    apply patch_read_ext (ν:=ν+2) valid hd
    intro y
    have b := contDiffAt_pi.mp ((u+v).patch_regular y (mem_ball_self hd))
    have c := contDiffAt_pi.mp (v.patch_regular y (mem_ball_self hd))
    have hm := (h y).regLeft _ (mem_closedBall_self hs.le)
    have hn := (h y).regRight _ (mem_closedBall_self hs.le)
    rw [SchauderPatch.read_sub,Pi.sub_apply,assemble_center,assemble_center,assemble_center]
    unfold driftRows
    rw [sub_sub_sub_comm,← rough_one_difference hm b c,← rough_one_difference hn b c,
      ← SchauderPatch.read_sub,← map_sub,add_sub_cancel_right]
  map_smul' t u := by
    apply patch_read_ext (ν:=ν+2) valid hd
    intro y
    simp only [SchauderPatch.read_smul,assemble_center,RingHom.id_apply]
    unfold driftRows
    rw [map_smul,SchauderPatch.read_smul,smul_sub]
    exact congrArg₂ (· - ·) (rough_smul ..) (rough_smul ..)

theorem read (law : DriftCompatible P p ν α δ m) (u : WeightedC2 P p ν α δ)
    (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) :
    (p y).read P (ν+2) (h.linear valid hd hs ν u) x = driftRows P p ν m (WeightedC2.toForm u) y x :=
  (law u).assemble_eq valid hd y x hx

theorem local_bound (law : DriftCompatible P p ν α δ m)
    (lt : s < δ) (le : s ≤ 1) (ha : 0 < α) (hb : α < 1) (u : WeightedC2 P p ν α δ) :
    PatchBound P p ν α s (driftCost K * ε * ‖u‖) (h.linear valid hd hs ν u) := by
  intro y j
  have k := h y
  have a := k.connection.rough_difference (u.bound.localBound y s lt) hs le ha hb
    k.regLeft k.regRight j
  apply a.of_eqOn
  intro x hx
  exact congrArg (fun z : E => z j) (h.read valid hd hs law u y x (closedBall_subset_ball lt hx)).symm

end MetricControl
end Ricci5.Kummer.RealGeometry
