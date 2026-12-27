import Ricci5.KummerPencilDefinite
import Ricci5.KummerB4Pullback

/-! # Pointwise regularity of linear maps in a fixed frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Coframe

open Kummer.Residual
open Pencil (Positive)
variable {V W E I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] {p x y z : V} {g h : V → Form V} {F : V → V} {R S : V → Lin V V}

theorem linear {f : E → Lin V W} {q : E} {n : WithTop ℕ∞} (a : Frame V I)
    (d : ∀ v, ContDiffAt ℝ n (fun t => f t v) q) : ContDiffAt ℝ n f q := by
  have e : f = fun t => ∑ i, (a.l i).smulRight (f t (a.e i)) := by
    funext t
    apply ContinuousLinearMap.ext
    intro w
    conv_lhs => rw [←a.expand w]
    simp only [map_sum,map_smul,sum_apply,ContinuousLinearMap.smulRight_apply]
  rw [e]
  apply ContDiffAt.sum
  intro i _
  have j := d (a.e i)
  fun_prop

theorem twice {f : V → W} (a : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q)
    (k : ContDiffAt ℝ 1 (fderiv ℝ f) p) : ContDiffAt ℝ 2 f p := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffAt_succ_iff_hasFDerivAt]
  exact ⟨_,⟨_,a,fun _ e => DifferentiableAt.hasFDerivAt e⟩,k⟩

end Ricci5.Coframe
