import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitCoreFrame

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instCoreShiftTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {ι : Type} {d D B ε : ℝ}

theorem ScaleChart.weight_two (z : ScaleChart d D) (s : z.small) :
    z.weight ≤ z.a^2 := by
  apply z.weight_gain.trans
  rw [gain,←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge z.ha
    (s.1.trans core_le_one) (by norm_num)

theorem InteriorList.reverse_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ι → ℝ} {U V : ι → C2 → E} (h : InteriorList δ (fun i => U i - V i))
    (a : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (U i) x)
    (b : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (V i) x) :
    InteriorList δ (fun i => V i - U i) := by
  intro r hr n
  obtain ⟨K,kp,bd⟩ := h r hr n
  refine ⟨K,kp,?_⟩
  intro i l hs hl x hx
  have m := closedBall_subset_ball hr.2 hx
  have u := (a i x m).of_le (by simp : (n:WithTop ℕ∞) ≤ ∞)
  have v := (b i x m).of_le (by simp : (n:WithTop ℕ∞) ≤ ∞)
  rw [jet_sub_finite v u l hl,norm_sub_rev,←jet_sub_finite u v l hl]
  exact bd i l hs hl x hx

theorem core_frame_list (hd : 0 < d) (hD : 0 < D) (B : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε ≤ η, ∀ {ι : Type} (z : ι → ScalePatch d D B ε) {J : ℝ}, 0 ≤ J →
      (∀ i, ‖matrixAct (z i).b.A - ContinuousLinearMap.id ℝ ChartTriple‖ ≤ J * (z i).b.a^2) →
      InteriorList (fun i => (z i).b.a^2) (fun i => (z i).exactFrame - (z i).b.bare) := by
  obtain ⟨η,ep,est⟩ := scale_patch_orders hd hD B
  refine ⟨η,ep,?_⟩
  intro ε he ι z J jp shift r hr n
  obtain ⟨G,gp,raw⟩ := ScaleChart.raw_bounds (D:=D) hd n
  obtain ⟨K,kp,bd⟩ := weighted_list_bound (fun i => i.reg) est hr n
  refine ⟨K+J*G,by positivity,?_⟩
  intro i l hs hl x hx
  let b := (z i).b
  have m := closedBall_subset_ball hr.2 hx
  have s : ContDiffAt ℝ ∞ (z i).X x := (z i).reg x m
  have v := b.bare_smooth x
  have w := b.model_smooth x
  let A := matrixAct b.A - ContinuousLinearMap.id ℝ ChartTriple
  have sh : ‖A (jetList l b.bare x)‖ ≤ J*G*b.a^2 := by
    apply (A.le_opNorm _).trans
    exact (mul_le_mul (shift i) (raw b x m l hs hl) (norm_nonneg _) (by positivity)).trans_eq (by
      unfold b;ring)
  have a : ‖jetList l (z i).X x‖ ≤ K*b.a^2 :=
    (bd ((z i).loosen he) l hs hl x hx).trans
      (mul_le_mul_of_nonneg_left (b.weight_two (z i).small) kp)
  change ‖jetList l (b.model + (z i).X - b.bare) x‖ ≤ (K+J*G)*b.a^2
  have f : ContDiffAt ℝ ∞ (b.model + (z i).X) x := w.add s
  rw [jet_sub_finite (f.of_le (by simp)) (v.of_le (by simp)) l hl,jet_add l w s,
    b.bare_action,jet_linear l _ v,add_comm,add_sub_assoc,add_mul]
  exact (norm_add_le _ _).trans (add_le_add a sh)

end Ricci5.Kummer.Forms.IndependentMarking
