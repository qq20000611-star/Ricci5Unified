import Ricci5.KummerIndependentWeight

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! From one period and the scaled spatial variable to the full product of all sixteen periods with the spatial variable. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame
set_option maxHeartbeats 2300000

open Metric Gram PoleFrame
namespace IndependentMarking
abbrev FullVariables := (Tip → Period) × ℍ

def selectTip (b : Tip) : FullVariables →L[ℝ] Variables :=
  ((ContinuousLinearMap.proj b : (Tip → Period) →L[ℝ] Period).comp
    (ContinuousLinearMap.fst ℝ (Tip → Period) ℍ)).prod (ContinuousLinearMap.snd ℝ _ _)

def fullSource (R : ℝ) (p : Tip → Period) (b : Tip) (i j : Fin 3) (v : FullVariables) :=
  source R i j (p b + v.1 b,v.2)

theorem full_bound {R : ℝ} {p u : Tip → Period} {b : Tip} {i j : Fin 3} {w : ℍ}
    (sm : ContDiffAt ℝ (⊤ : ℕ∞) (source R i j) (p b + u b,w)) (n : ℕ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fullSource R p b i j) (u,w) ∧
    ‖iteratedFDeriv ℝ n (fullSource R p b i j) (u,w)‖ ≤
      ‖iteratedFDeriv ℝ n (source R i j) (p b + u b,w)‖ := by
  let L := selectTip b
  let v := (u,w)
  let g := fun q : Variables => source R i j ((p b,0)+q)
  have eq : (p b,0)+L v = (p b+u b,w) := by
    change (p b+u b,0+w) = _
    rw [zero_add]
  have reg : ContDiffAt ℝ (⊤ : ℕ∞) g (L v) :=
    (eq.symm ▸ sm : ContDiffAt ℝ (⊤ : ℕ∞) (source R i j) ((p b,0)+L v)).comp
      (L v) (contDiffAt_const.add contDiffAt_id)
  have funEq : fullSource R p b i j = g ∘ L := by
    funext z
    change _ = source R i j (p b + z.1 b,0+z.2)
    rw [zero_add]
    rfl
  rw [funEq]
  refine ⟨reg.comp v L.contDiff.contDiffAt,?_⟩
  have dn : ContDiffAt ℝ n g (L v) := reg.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨U,hU,op,hv⟩ := _root_.mem_nhds_iff.mp (dn.eventually (by simp))
  have diff : ContDiffOn ℝ n g U := fun y hy => (show ContDiffAt ℝ n g y from hU hy).contDiffWithinAt
  have pre := op.preimage L.continuous
  have e := L.iteratedFDerivWithin_comp_right diff op.uniqueDiffOn pre.uniqueDiffOn hv (i:=n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n pre hv,iteratedFDerivWithin_of_isOpen n op hv] at e
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul,Prod.norm_def,Prod.norm_def]
    exact max_le_max (norm_le_pi_norm z.1 b) le_rfl
  have prod : (∏ _i : Fin n, ‖L‖) ≤ 1 := by
    simpa using pow_le_one₀ (norm_nonneg L) hL (n:=n)
  change ‖iteratedFDeriv ℝ n (g ∘ L) v‖ ≤ _
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) prod).trans ?_
  dsimp only [g]
  rw [iteratedFDeriv_comp_add_left,eq]
end IndependentMarking

end Ricci5.Kummer.Forms
