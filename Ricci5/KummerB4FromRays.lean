import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # A continuous field of ray derivatives is the Fréchet derivative -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : V → E} {D : V → V →L[ℝ] E} {x : V}

theorem from_rays (c : ContinuousAt D x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v, HasDerivAt (fun t : ℝ => f (y + t • v)) (D y v) 0) :
    HasFDerivAt f (D x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,d,u⟩ := Metric.eventually_nhds_iff.mp
    (h.and (c.tendsto.eventually (Metric.ball_mem_nhds (D x) hε)))
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ,d,fun v hv => ?_⟩
  rw [dist_zero_right] at hv
  have e (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : dist (x+s•v) x < δ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hv
  let g := fun t : ℝ => f (x+t•v) - t • D x v
  let a := fun t : ℝ => (D (x+t•v) - D x) v
  have t (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivWithinAt g (a s) (Icc 0 1) s := by
    have b := (u (e s hs)).1 v
    rw [←sub_self s] at b
    have w := (HasDerivAt.comp_sub_const s s b).sub ((hasDerivAt_id' s).smul_const (D x v))
    simpa only [g,a,sub_apply,one_smul,
      add_assoc x,← add_smul,add_sub_cancel] using! w.hasDerivWithinAt (s:=Icc 0 1)
  have m := norm_image_sub_le_of_norm_deriv_le_segment_01' t (C:=ε * ‖v‖) (by
    intro s hs
    have b : ‖D (x+s•v) - D x‖ < ε := by
      rw [←dist_eq_norm]; exact (u (e s ⟨hs.1,hs.2.le⟩)).2
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right b.le (norm_nonneg v)))
  simpa only [g,one_smul,zero_smul,add_zero,sub_zero,sub_right_comm _ (D x v)] using m

end Ricci5.Kummer.Residual
