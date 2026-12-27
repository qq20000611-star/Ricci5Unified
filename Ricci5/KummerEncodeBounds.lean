import Ricci5.KummerEncodeCompact
import Ricci5.KummerCompactLipschitz
import Ricci5.KummerEncodeProjection
import Mathlib.Topology.MetricSpace.Thickening

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A uniform neighbourhood and Lipschitz constant for affine coordinates
and their covector rows. Only the first lift needs to satisfy the compact
annulus and encoded coordinate bounds. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric Concentration EHMaximum.RealChart Schauder

theorem encode_bounds {δ D : ℝ} (hd : 0 < δ) (hD : 0 < D) :
    ∃ d M : ℝ, 0 < d ∧ 0 < M ∧ ∀ (i : Bool) (j : I) (p : C2),
      lead i p ≠ 0 → 1/2 ≤ flatNorm p → flatNorm p ≤ 2*D^2 →
      ‖coord (encodeFlat i p)‖ ≤ δ⁻¹ → ∀ w : C2, ‖p-w‖ < d →
        lead i w ≠ 0 ∧
        ‖coord (encodeFlat i p) - coord (encodeFlat i w)‖ ≤ M * ‖p-w‖ ∧
        ‖encodeRow i j p‖ ≤ M ∧ ‖encodeRow i j p - encodeRow i j w‖ ≤ M * ‖p-w‖ := by
  obtain ⟨K,hK,away,mem⟩ := encode_compact hd hD
  let F (i : Bool) (p : C2) : E × (I → E →L[ℝ] ℝ) :=
    (coord (encodeFlat i p),fun j => encodeRow i j p)
  have side (i : Bool) : ∃ d M : ℝ, 0 < d ∧ 0 < M ∧ ∀ p ∈ K i, ∀ w : C2, ‖p-w‖ < d →
      lead i w ≠ 0 ∧ ‖F i p‖ ≤ M ∧ ‖F i p - F i w‖ ≤ M * ‖p-w‖ := by
    have cl : Continuous (lead i) := by cases i; exact continuous_fst; exact continuous_snd
    obtain ⟨r,hr,sub⟩ := (hK i).exists_thickening_subset_open
      (isOpen_ne_fun cl (continuous_const (y:=(0:ℂ)))) (fun p hp => away i p hp)
    have sm (p : C2) (hp : p ∈ K i) : ContDiffAt ℝ 1 (F i) p := by
      have a : ContDiffAt ℝ 1 (encodeFlat i) p :=
        ((encode_analytic i (away i p hp)).restrict_scalars ℝ).of_le (by simp)
      exact (coord.contDiff.contDiffAt.comp p a).prodMk
        (contDiffAt_pi.mpr (fun j => encodeRow_smooth i j (away i p hp)))
    obtain ⟨d,M,hdi,hM,lip⟩ := compact_lip_near (hK i) sm
    obtain ⟨B,bd⟩ := (hK i).exists_bound_of_continuousOn (f:=F i)
      (fun p hp => (sm p hp).continuousAt.continuousWithinAt)
    refine ⟨min r d,max M B,lt_min hr hdi,hM.trans_le (le_max_left _ _),?_⟩
    intro p hp w hw
    have inside : w ∈ ball p r := mem_ball.mpr (by
      rw [dist_comm,dist_eq_norm]
      exact (lt_min_iff.mp hw).1)
    exact ⟨sub (ball_subset_thickening hp r inside),(bd p hp).trans (le_max_right _ _),
      (lip p hp w (lt_min_iff.mp hw).2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  choose d M pos good estimates using side
  refine ⟨min (d false) (d true),max (M false) (M true),lt_min (pos _) (pos _),
    (good false).trans_le (le_max_left _ _),?_⟩
  intro i j p nz low high bound w hw
  have small : ‖p-w‖ < d i := by cases i; exact (lt_min_iff.mp hw).1; exact (lt_min_iff.mp hw).2
  have big : M i ≤ max (M false) (M true) := by cases i; exact le_max_left _ _; exact le_max_right _ _
  obtain ⟨valid,val,diff⟩ := estimates i p (mem i p nz low high bound) w small
  have osc := diff.trans (mul_le_mul_of_nonneg_right big (norm_nonneg _))
  exact ⟨valid,(le_max_left _ _).trans osc,
    (norm_le_pi_norm (F i p).2 j).trans ((le_max_right _ _).trans (val.trans big)),
    (norm_le_pi_norm (F i p - F i w).2 j).trans ((le_max_right _ _).trans osc)⟩

end Ricci5.Kummer.RealGeometry
