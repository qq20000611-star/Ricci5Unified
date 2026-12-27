import Ricci5.KummerMetricDrift
import Ricci5.KummerPatchBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The operator estimate uses the geometric source norm, with every
test allowed. Its constant separates the comparison of the charts
from the algebraic bound on the two normalized metrics. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

variable {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ s ε K C : ℝ} {m : ChartMetrics}

def RepresentsDrift (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (ν α δ : ℝ) (m : ChartMetrics)
    (A : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α) : Prop :=
  ∀ u y, ∀ x ∈ ball (p y).center δ,
    (p y).read P (ν+2) (TestSource.toForm (A u)) x = driftRows P p ν m (WeightedC2.toForm u) y x

theorem RepresentsDrift.unique {A D : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α}
    (a : RepresentsDrift P p ν α δ m A) (b : RepresentsDrift P p ν α δ m D)
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) : A = D := by
  apply ContinuousLinearMap.ext
  intro u
  apply TestSource.toForm_injective P ν α
  apply patch_read_ext (ν:=ν+2) valid hd
  intro y
  exact (a u y _ (mem_ball_self hd)).trans (b u y _ (mem_ball_self hd)).symm

theorem MetricControl.bounded (h : MetricControl P p α s ε K m)
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (hs : 0 < s) (lt : s < δ) (le : s ≤ 1) (ha : 0 < α) (hb : α < 1)
    (he : 0 ≤ ε) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (cmp : PatchComparison P p ν α s C) (law : DriftCompatible P p ν α δ m) :
    ∃ A : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α,
      ‖A‖ ≤ C * driftCost K * ε ∧ RepresentsDrift P p ν α δ m A := by
  let L := h.linear valid hd hs ν
  have nn := driftCost_nonneg hk
  have b (u : WeightedC2 P p ν α δ) : TestBound P ν α (C * driftCost K * ε * ‖u‖) (L u) := by
    rw [mul_assoc C, mul_assoc C]
    exact cmp (by positivity) (h.local_bound valid hd hs law lt le ha hb u)
  let T : WeightedC2 P p ν α δ →ₗ[ℝ] TestSource P ν α := {
    toFun u := TestSource.ofBound (b u)
    map_add' u v := by
      apply TestSource.toForm_injective P ν α
      rw [map_add TestSource.toForm]
      exact map_add L u v
    map_smul' t u := by
      apply TestSource.toForm_injective P ν α
      rw [RingHom.id_apply,map_smul TestSource.toForm]
      exact map_smul L t u }
  have bound (u) : ‖T u‖ ≤ C * driftCost K * ε * ‖u‖ := TestSource.ofBound_norm_le (b u)
  exact ⟨T.mkContinuous _ bound,ContinuousLinearMap.opNorm_le_bound _ (by positivity) bound,
    h.read valid hd hs law⟩

/-- No overlap identity is needed to estimate the residual in one ball. -/
theorem MetricPair.residual {o : E} {g b : SecondOrder.MetricField}
    {v f : E → E} {M : ℝ} (h : MetricPair g b (closedBall o s) s α ε K)
    (hs : 0 < s) (le : s ≤ 1) (ha : 0 < α) (hb : α < 1)
    (hv : OnBall v o s α M) (eq : ∀ x ∈ closedBall o s, roughOne b v x = f x) (j : I) :
    Box (closedBall o s) s α (fun x => roughOne g v x j - f x j) (driftCost K * ε * M) := by
  apply (h.connection.rough_difference hv hs le ha hb h.regLeft h.regRight j).of_eqOn
  intro x hx
  exact congrArg (fun z : E => roughOne g v x j - z j) (eq x hx)

end Ricci5.Kummer.RealGeometry
