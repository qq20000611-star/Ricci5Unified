import Ricci5.KummerCapLensHeat
import Ricci5.KummerReadingEnlarge

/-! # Uniform geometric bounds on the enlarged core observation domains -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLens

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix Upgrade
open CapRead (realPoint site place entry)
open BaseMetric (lateral height)
variable {p q : C2}
  {x : E} {z : Y} {r s t T α : ℝ}

open Cylinder
variable {D : E →L[ℝ] E} {V H : J → Field} {B : E ≃L[ℝ] E}

open CapScale (dilate)
open Reading (shrink shrink_pos)

theorem transverse (x : E) : ‖lateral x‖ ≤ ‖x‖ := by
  have k := Outside.norm (lateral x) (height x)
  rw [BaseMetric.split,flatNorm,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at k
  apply le_trans _ (Outer.off_bound x)
  rw [Prod.norm_def]
  exact max_le (le_of_sq_le_sq (by linarith [sq_nonneg ‖(lateral x).2‖]) (norm_nonneg _))
    (le_of_sq_le_sq (by linarith [sq_nonneg ‖(lateral x).1‖]) (norm_nonneg _))

variable [FlatShape]
theorem moved (L : Main.Setup) (h : ‖p‖ ≤ 4) (l : ‖x‖ ≤ 2) :
    ‖p + shrink L • lateral x‖ ≤ 5 := by
  have d := (transverse x).trans l
  have a : shrink L ≤ 1/32 := min_le_left _ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (shrink_pos L)]
  nlinarith [shrink_pos L]

omit [FlatShape] in
theorem reach (h : ‖p‖ ≤ 5) : radiusSq p ≤ 130 := by
  have f := (norm_fst_le p).trans h
  have g := (norm_snd_le p).trans h
  rw [radiusSq,CapMetric.weight,Complex.normSq_eq_norm_sq]
  have a : ‖p.1‖^2 ≤ 25 := by nlinarith [norm_nonneg p.1]
  exact (mul_le_mul g (add_le_add_right a 1) (by positivity) (by norm_num)).trans (by norm_num)

open AxialFamily (patch)

theorem small_patch : patch < 1 := by
  have a := coreRadius_le
  norm_num [gateRadius] at a
  unfold AxialFamily.patch
  nlinarith [coreRadius_pos]

theorem tiny (h : 256*r ≤ patch) : r < 1 := by linarith [small_patch]

theorem inner (e : 0 < r) (k : 256*r ≤ patch) (h : ‖p‖ ≤ 5) : dilate r p ∈ affineDomain := by
  change radiusSq _ < coreRadius ^ 2
  rw [CapScale.dilate_radius]
  have f := mul_le_mul_of_nonneg_left (reach h) (sq_nonneg r)
  have l := tiny k
  unfold AxialFamily.patch at k
  nlinarith

end Ricci5.CapLens
