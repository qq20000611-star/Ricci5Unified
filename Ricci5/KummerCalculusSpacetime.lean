import Ricci5.KummerCalculusSecond

/-! # Explicit spatial dependence in second-order compositions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Calculus

open Kummer.AxisHeat AtlasHeat Parametrix
open ProductAtlas (Mild mild)
variable {I : Type} [Fintype I] {T α : ℝ} {F : I → Field} {φ : (I → ℝ) → ℝ} {z : Y}

def split (f : (I ⊕ Ix) → ℝ) : (I → ℝ) × E :=
  (fun i => f (.inl i),HeatGauge.eu (fun i => f (.inr i)))

theorem split_smooth : ContDiff ℝ ∞ (split (I:=I)) := by
  have k (i : I ⊕ Ix) : ContDiff ℝ ∞ (fun f : (I ⊕ Ix) → ℝ => f i) :=
    (ContinuousLinearMap.proj i : ((I ⊕ Ix) → ℝ) →L[ℝ] ℝ).contDiff
  exact (contDiff_pi.mpr fun i => k (.inl i)).prodMk
    (HeatGauge.eu.contDiff.comp (contDiff_pi.mpr fun i => k (.inr i)))

theorem spatial_post (k : Fraction α) (p : 0 < T) (h : ∀ i, Second T α (F i) z)
    {f : (I → ℝ) × E → ℝ} (s : ContDiffAt ℝ 3 f (vec F z,z.2)) :
    Second T α (fun y => f (vec F y,y.2)) z := by
  let a : Ix → Field := fun i y => y.2 i
  have d : ∀ i, Second T α (Sum.elim F a i) z :=
    combine h (fun i => location k p i)
  have e (y : Y) : split (vec (Sum.elim F a) y) = (vec F y,y.2) := by
    exact Prod.ext rfl (HeatGauge.eu.apply_symm_apply _)
  have m : ContDiffAt ℝ 3 (f ∘ split) (vec (Sum.elim F a) z) := by
    apply ContDiffAt.comp _ _ (split_smooth.contDiffAt.of_le (by simp))
    rwa [e]
  have v := second k p d m
  simpa only [post,Function.comp_def,e] using v

end Ricci5.Calculus
