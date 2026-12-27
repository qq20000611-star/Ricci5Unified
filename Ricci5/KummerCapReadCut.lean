import Ricci5.KummerTransverseRaw

/-! # A fixed smooth localization supported strictly inside the affine cap -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapRead

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open Kummer.Residual (Form)
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {T α S t r s : ℝ} {z y : Y} {x : E} {p q i j : C2}
  {a a' : Arc} {b b' : Tip} {d d' : Bool} {c : J}

variable [FlatShape] {W V U : Tensor} {P : FiveManifold}

open Kummer.Radial

def keep (S : ℝ) (p : C2) := cutoff (fibreSquare p / S^2)

theorem keep_smooth (S : ℝ) : ContDiff ℝ ∞ (keep S) := by
  have k : ContDiff ℝ ∞ fibreSquare :=
    (normSq_smooth.comp contDiff_snd).mul ((CapMetric.weight_smooth.comp contDiff_fst).pow 2)
  exact cutoff_smooth.comp (k.div_const _)

theorem keep_eq (S : ℝ) (p : C2) : keep S p = cutoff ((radiusSq p)^2 / S^2) := by
  rw [radiusSq_square]
  rfl

theorem full (s : Collar.Fits S) (h : radiusSq p ≤ S) : keep S p = 1 := by
  rw [keep_eq]
  exact cutoff_inner ((div_le_one (sq_pos_of_pos s.pos)).mpr
    (pow_le_pow_left₀ (radiusSq_nonneg _) h 2))

theorem zero (s : Collar.Fits S) (h : 2*S ≤ radiusSq p) : keep S p = 0 := by
  rw [keep_eq]
  apply cutoff_outer
  rw [le_div_iff₀ (sq_pos_of_pos s.pos)]
  have := s.pos
  nlinarith

theorem inside (s : Collar.Fits S) (h : radiusSq p ≤ 2*S) : p ∈ affineDomain := by
  change radiusSq p < coreRadius^2
  nlinarith [s.fit,s.pos]

theorem off (s : Collar.Fits S) (h : p ∉ affineDomain) : ∀ᶠ q in 𝓝 p, keep S q = 0 := by
  have k := lt_of_not_ge (fun t => h (inside s t))
  filter_upwards [radiusSq_continuous.continuousAt.eventually (lt_mem_nhds k)] with q e
  exact zero s e.le

theorem switch (S : ℝ) (h : p.1 ≠ 0) : keep S (affineChange p) = keep S p := by
  rw [keep,EHMaximum.fibreSquare_change h]
  rfl

end Ricci5.CapRead
