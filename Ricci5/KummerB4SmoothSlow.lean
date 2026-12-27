import Ricci5.KummerB4SmoothVelocity
import Ricci5.KummerB4SlowZero

/-! # Smoothness of anisotropic and product data -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : WithTop ENat}

@[fun_prop] theorem smooth_stretch {k : U → ℝ}
    (sk : ContDiff ℝ n k) :
    ContDiff ℝ n (fun p => stretch (X:=X) (k p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [stretch_apply]; fun_prop

@[fun_prop] theorem smooth_Jet_slow {g : U → Jet (Space X)} {k : U → ℝ}
    (sg : ContDiff ℝ n g) (sk : ContDiff ℝ n k) :
    ContDiff ℝ n (fun p => Jet.slow (g p) (k p)) := by
  unfold Jet.slow
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · fun_prop
  · fun_prop
  · repeat' (apply contDiff_clm_apply_iff.mpr; intro)
    simp only [bundle2_apply]; fun_prop

@[fun_prop] theorem smooth_Shift_slow {b : U → Shift X} {k : U → ℝ}
    (sb : ContDiff ℝ n b) (sk : ContDiff ℝ n k) :
    ContDiff ℝ n (fun p => Shift.slow (b p) (k p)) := by
  unfold Shift.slow
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · fun_prop
  · fun_prop
  · repeat' (apply contDiff_clm_apply_iff.mpr; intro)
    simp only [bundle2_apply]; fun_prop

@[fun_prop] theorem smooth_Jet_leaf {g : U → Jet (Space X)}
    (sg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p => Jet.leaf (g p)) := by
  unfold Jet.leaf
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  all_goals
    repeat' (apply contDiff_clm_apply_iff.mpr; intro)
    first | simp only [bundle2_apply] | simp only [bundle3_apply] | simp only [bundle4_apply]
    fun_prop

@[fun_prop] theorem smooth_block {k : U → ℝ} {T : U → Form X}
    (sk : ContDiff ℝ n k) (sT : ContDiff ℝ n T) :
    ContDiff ℝ n (fun p => block (k p) (T p)) := by
  repeat' (apply contDiff_clm_apply_iff.mpr; intro)
  simp only [block_apply]; fun_prop

@[fun_prop] theorem smooth_Jet_product {σ : U → Jet X} {k : U → ℝ}
    (sσ : ContDiff ℝ n σ) (sk : ContDiff ℝ n k) :
    ContDiff ℝ n (fun p => Jet.product (σ p) (k p)) := by
  unfold Jet.product
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · fun_prop
  · repeat' (apply contDiff_clm_apply_iff.mpr; intro)
    simp only [bundle3_apply]; fun_prop
  · repeat' (apply contDiff_clm_apply_iff.mpr; intro)
    simp only [bundle4_apply]; fun_prop

end Ricci5.Kummer.Residual
