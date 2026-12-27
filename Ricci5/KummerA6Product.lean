import Ricci5.KummerA6Young
import Ricci5.KummerA6Comparison

/-! # Young integration by parts at complementary time regularity -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Young
open Sewing
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a b x y z γ β C D : ℝ} {f : ℝ → E} {g : ℝ → F}

variable (B : E →L[ℝ] F →L[ℝ] G)

theorem cross (h : Path a b γ C f) (k : Path a b β D g) (i : Sewing.Sub a b x y) :
    ‖B (f y-f x) (g y-g x)‖ ≤ ‖B‖*C*D*(y-x)^(γ+β) := by
  have r := h.nn
  have t := sub_nonneg.mpr i.order
  refine ((B.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (h.on i)
    (norm_nonneg B)) (k.on i) (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [Real.rpow_add' t (add_pos h.pos k.pos).ne']
  ring

theorem by_parts [CompleteSpace G] (h : Path a b γ C f) (k : Path a b β D g)
    (p : 1 < γ+β) (i : Sewing.Sub a b x y) :
    integral B f g x y + integral B.flip g f x y = B (f y) (g y) - B (f x) (g x) := by
  let A := fun u v => increment B f g u v + increment B.flip g f u v
  have j : Tendsto (fun n => sums A n x y) atTop (𝓝 (B (f y) (g y)-B (f x) (g x))) := by
    refine identify (d:= fun t => B (f t) (g t)) (D:=‖B‖*C*D) p i ?_
    intro u v e
    rw [dist_comm,dist_eq_norm,show B (f v) (g v) - B (f u) (g u) - A u v =
      B (f v-f u) (g v-g u) by
        simp only [A,increment,ContinuousLinearMap.flip_apply,map_sub,sub_apply]; abel]
    exact cross B h k e
  simp only [A,sums_add] at j
  exact tendsto_nhds_unique (((control B h k p).limit i).add
    ((control B.flip k h ((add_comm γ β) ▸ p)).limit i)) j

theorem stable [CompleteSpace G] {ι : Type*} {L : Filter ι}
    {u : ι → ℝ → E} {v : ι → ℝ → F} (h : Path a b γ C f) (k : Path a b β D g)
    (p : 1 < γ+β) (i : Sewing.Sub a b x y)
    (bnd : ∀ᶠ j in L, Path a b γ C (u j) ∧ Path a b β D (v j))
    (hf : ∀ t ∈ Icc a b, Tendsto (fun j => u j t) L (𝓝 (f t)))
    (hg : ∀ t ∈ Icc a b, Tendsto (fun j => v j t) L (𝓝 (g t))) :
    Tendsto (fun j => integral B (u j) (v j) x y) L (𝓝 (integral B f g x y)) := by
  refine (control B h k p).pointwise (G:=fun j => increment B (u j) (v j)) i
    (bnd.mono fun _ e => control B e.1 e.2 p) ?_
  intro s t m
  have c : Continuous (fun z : E × F => B z.1 z.2) :=
    (B.continuous.comp continuous_fst).clm_apply continuous_snd
  exact (c.tendsto (f s,g t-g s)).comp
    ((hf _ m.first).prodMk_nhds ((hg _ m.last).sub (hg _ m.first)))

end Young

end Ricci5.A6
