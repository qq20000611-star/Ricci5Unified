import Ricci5.KummerIndependentSource

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The scale weight a^(117/32) for all derivatives of the normalized intersection defect, with both geometric scale parameters tied to the given period. The fixed-amplitude restriction follows the earlier wedge estimate. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame
set_option maxHeartbeats 2300000

open Metric Gram PoleFrame
namespace IndependentMarking

private theorem fixed_source_bound {f : ℝ × Variables → ℝ} {t : ℝ} {v : Variables} {n : ℕ}
    (hf : ContDiffAt ℝ n f (t,v)) :
    ‖iteratedFDeriv ℝ n (fun y => f (t,y)) v‖≤‖iteratedFDeriv ℝ n f (t,v)‖ := by
  let L := (0 : Variables →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Variables)
  let g := fun y : ℝ × Variables => f ((t,0)+y)
  have ht : (t,0)+L v=(t,v) := by simp [L]
  have hg : ContDiffAt ℝ n g (L v) := by
    exact (ht ▸ hf : ContDiffAt ℝ n f ((t,0)+L v)).comp (L v) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨U,hU,hopen,hv⟩ := _root_.mem_nhds_iff.mp (hg.eventually (by simp))
  have hdiff : ContDiffOn ℝ n g U := fun y hy => (show ContDiffAt ℝ n g y from hU hy).contDiffWithinAt
  have hpre := hopen.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right hdiff hopen.uniqueDiffOn hpre.uniqueDiffOn hv (i:=n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hpre hv,iteratedFDerivWithin_of_isOpen n hopen hv] at he
  have hL : ‖L‖≤1 := L.opNorm_le_bound zero_le_one (fun y => by simp [L,Prod.norm_def])
  have hfun : g ∘ L=(fun y => f (t,y)) := by funext y; simp [g,L]
  rw [←hfun,he]
  refine ((iteratedFDeriv ℝ n g (L v)).norm_compContinuousLinearMap_le _).trans ?_
  have hprod : (∏ _ : Fin n, ‖L‖)≤1 := by simpa using (pow_le_one₀ (norm_nonneg L) hL : ‖L‖^n≤1)
  have hjet : iteratedFDeriv ℝ n g (L v)=iteratedFDeriv ℝ n f (t,v) := by
    dsimp only [g]
    rw [iteratedFDeriv_comp_add_left,ht]
  simpa only [hjet,mul_one] using mul_le_mul_of_nonneg_left hprod (norm_nonneg (iteratedFDeriv ℝ n g (L v)))

set_option maxHeartbeats 700000 in


theorem weighted_source_all_directions {c : ℝ} (hc : 0 < c) (C B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (i j : Fin 3), ∃ K : ℝ, 0 < K ∧
    ∀ R : ℝ, 0 < R → R^28 ≤ ε → ∀ v ∈ region c C B,
      ContDiffAt ℝ (⊤ : ℕ∞) (source R i j) v ∧
      R^(5/4:ℝ) * ‖iteratedFDeriv ℝ n (source R i j) v‖ ≤ K*(R^8)^(117/32:ℝ) := by
  obtain ⟨ε,ep,get⟩ := restricted_bound hc C B
  refine ⟨ε,ep,fun n i j => ?_⟩
  obtain ⟨K,kp,bound⟩ := get n i j
  refine ⟨K,kp,?_⟩
  intro R hR hε v hv
  obtain ⟨pos,b⟩ := bound (R^28) ⟨(pow_pos hR _).le,hε⟩ v hv
  have sm := restricted_smooth (w:=(R^28,v)) (hc.trans_le hv.1.1) pos i j
  have e : source R i j = (R^28) • (fun y : Variables => restricted i j (R^28,y)) := by
    funext y
    rw [source,physical_rescaled hR (by positivity)]
    rfl
  have sc : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Variables => restricted i j (R^28,y)) v :=
    sm.comp v (contDiffAt_const.prodMk contDiffAt_id)
  rw [e]
  refine ⟨contDiffAt_const.smul sc,?_⟩
  have hnorm := (fixed_source_bound (f:=restricted i j) (t:=R^28) (v:=v)
    (sm.of_le (WithTop.coe_le_coe.mpr le_top)) (n:=n)).trans b
  have hw : R^(5/4:ℝ)*R^28=(R^8)^(117/32:ℝ) := by
    rw [←Real.rpow_natCast_mul hR.le,←Real.rpow_natCast R 28,←Real.rpow_add hR]
    norm_num
  rw [iteratedFDeriv_const_smul_apply (a:=R^28) (sc.of_le (WithTop.coe_le_coe.mpr le_top)),
    norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hR 28),←mul_assoc,hw,mul_comm K]
  exact mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg (pow_pos hR 8).le _)

end IndependentMarking

end Ricci5.Kummer.Forms
