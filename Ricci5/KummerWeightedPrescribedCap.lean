import Ricci5.KummerCapProfileJets

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The full mixed derivative estimate in the actual prescribed parameters. -/
noncomputable section
open Set Function Filter Topology Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart PoleFrame
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
local notation "∞" => (⊤ : ℕ∞)

theorem cap_source_estimate {b : Tip} {i j : Fin 3} {R K : ℝ} {p u : Labels} {w : ℍ}
    (hr : 0 < R) (n : ℕ) (sm : ContDiffAt ℝ ∞ (capProfile b i j) (R,p+u,w))
    (h : ‖iteratedFDeriv ℝ n (capProfile b i j) (R,p+u,w)‖ ≤ K) :
    ContDiffAt ℝ ∞ (capSource R p b i j) (u,w) ∧
      R^(5/4:ℝ) * ‖iteratedFDeriv ℝ n (capSource R p b i j) (u,w)‖ ≤
        K * (R^8)^(117/32:ℝ) := by
  let f := fun v => capProfile b i j (R,v)
  let t : FullVariables := (p,0)
  have e : t + (u,w) = (p+u,w) := by simp [t]
  have sf : ContDiffAt ℝ ∞ f (t+(u,w)) := by
    rw [e]
    exact sm.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have st : ContDiffAt ℝ ∞ (fun z => f (t+z)) (u,w) :=
    sf.comp _ (contDiffAt_const.add contDiffAt_id)
  have ef : capSource R p b i j = R^28 • (fun z => f (t+z)) := by
    funext z
    obtain ⟨z,y⟩ := z
    simp [capSource,t,f]
  have hf : ‖iteratedFDeriv ℝ n f (p+u,w)‖ ≤ K :=
    (slice_bound (n:=n) (sm.of_le (WithTop.coe_le_coe.mpr le_top))).trans h
  have hw : R^(5/4:ℝ)*R^28=(R^8)^(117/32:ℝ) := by
    rw [←Real.rpow_natCast_mul hr.le,←Real.rpow_natCast R 28,←Real.rpow_add hr]
    norm_num
  rw [ef]
  refine ⟨contDiffAt_const.smul st,?_⟩
  rw [iteratedFDeriv_const_smul_apply (a:=R^28) (st.of_le (WithTop.coe_le_coe.mpr le_top)),
    norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hr 28),iteratedFDeriv_comp_add_left,e,
    ←mul_assoc,hw,mul_comm K]
  exact mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg (pow_pos hr 8).le _)

end Ricci5.Kummer.Forms.IndependentMarking
