import Ricci5.KummerIndependentWedge

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On the annulus of relative periods the physical radial factors are functions of the period itself. Differentiating this restricted profile accounts for both changes of scale, also at the poles. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame
set_option maxHeartbeats 2300000

open Metric Gram PoleFrame
namespace IndependentMarking
local notation "∞" => (⊤ : ℕ∞)

def restricted (i j : Fin 3) (w : ℝ × Variables) :=
  profile i j (w.1, relativeData w.2)

theorem ratio_pos {p : Period} (hp : 0 < magnitude p) :
    0 < capRatio p ∧ 0 < shellRatio p := by
  have a := Real.sqrt_pos.mpr (div_pos hp Real.pi_pos)
  exact ⟨a,Real.sqrt_pos.mpr (Real.sqrt_pos.mpr a)⟩

theorem relative_smooth {v : Variables} (hp : 0 < magnitude v.1) :
    ContDiffAt ℝ ∞ relativeData v := by
  have a : ContDiffAt ℝ ∞ capRatio v.1 :=
    ((mag_smooth hp).div_const Real.pi).sqrt (div_pos hp Real.pi_pos).ne'
  have b : ContDiffAt ℝ ∞ shellRatio v.1 :=
    (a.sqrt (ratio_pos hp).1.ne').sqrt (Real.sqrt_pos.mpr (ratio_pos hp).1).ne'
  exact (((a.prodMk b).comp v contDiffAt_fst).prodMk contDiffAt_id)

theorem restricted_smooth {w : ℝ × Variables} (hp : 0 < magnitude w.2.1)
    (h : 0 < 1 + w.1 * radialPart (relativeData w.2)) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (restricted i j) w := by
  have e := profile_smooth (i:=i) (j:=j) (w:=(w.1,relativeData w.2))
    (ratio_pos hp).2.ne' hp h
  exact e.comp (f:=fun z : ℝ × Variables => (z.1,relativeData z.2)) w
    (contDiffAt_fst.prodMk ((relative_smooth hp).comp w contDiffAt_snd))

def region (c C B : ℝ) : Set Variables := annulus c C ×ˢ closedBall (0:ℍ) B

theorem restricted_bound {c : ℝ} (hc : 0 < c) (C B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (i j : Fin 3), ∃ K : ℝ, 0 < K ∧
    ∀ t ∈ Icc 0 ε, ∀ v ∈ region c C B, 0 < 1 + t * radialPart (relativeData v) ∧
      ‖iteratedFDeriv ℝ n (restricted i j) (t,v)‖ ≤ K := by
  have compact : IsCompact (region c C B) := (compact_annulus _ _).prod (isCompact_closedBall _ _)
  have hp (v) (hv : v ∈ region c C B) := hc.trans_le hv.1.1
  have ct : ContinuousOn (fun v => |radialPart (relativeData v)|) (region c C B) := by
    intro v hv
    exact ((radialPart_smooth (v:=relativeData v) (ratio_pos (hp v hv)).2.ne').comp v
      (relative_smooth (hp v hv))).continuousAt.abs.continuousWithinAt
  obtain ⟨L,l⟩ := compact.bddAbove_image ct
  let A := max L 1
  have ap : 0 < A := one_pos.trans_le (le_max_right _ _)
  let ε := 1/(2*A)
  have ep : 0 < ε := by unfold ε; positivity
  have hpos (t) (ht : t ∈ Icc 0 ε) (v) (hv : v ∈ region c C B) :
      0 < 1 + t * radialPart (relativeData v) := by
    have lo := (abs_le.mp ((l (mem_image_of_mem _ hv)).trans (le_max_left L 1))).1
    have b := mul_le_mul_of_nonneg_left lo ht.1
    have lt := (le_div_iff₀ (by positivity : 0 < 2*A)).mp ht.2
    nlinarith
  refine ⟨ε,ep,fun n i j => ?_⟩
  have cont : ContinuousOn (fun w => ‖iteratedFDeriv ℝ n (restricted i j) w‖)
      (Icc 0 ε ×ˢ region c C B) := by
    intro w hw
    have sm := restricted_smooth (w:=w) (hp _ hw.2) (hpos _ hw.1 _ hw.2) i j
    exact (sm.differentiableAt_iteratedFDeriv
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))).continuousAt.norm.continuousWithinAt
  obtain ⟨K,k⟩ := (isCompact_Icc.prod compact).bddAbove_image cont
  exact ⟨max K 1,one_pos.trans_le (le_max_right _ _),fun t ht v hv =>
    ⟨hpos t ht v hv,(k (mem_image_of_mem _ ⟨ht,hv⟩)).trans (le_max_left _ _)⟩⟩

end IndependentMarking

end Ricci5.Kummer.Forms
