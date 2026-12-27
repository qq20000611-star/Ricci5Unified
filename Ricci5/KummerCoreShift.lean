import Ricci5.EguchiHansonCenteredInterior
import Ricci5.EguchiHansonRealGram

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Transfer short displacements from a normalized cap cube to the real
coordinates of a centered patch. The translation cancels, so only the
operator norm of the frozen tangent frame enters. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm HodgeAffine EHMaximum.RealChart Schauder

theorem core_shift {M s : ℝ} (hm : 0 < M) (hs : 0 < s) :
    ∃ θ H : ℝ, 0 < θ ∧ 0 < H ∧ ∀ (p : C2), ‖(CenteredCap.adapted p).tangent‖ ≤ M →
      ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ (x z : E), ‖x-z‖ < θ*h →
        let v := coord (CenteredCap.location p x)
        let w := coord (CenteredCap.location p z)
        w ∈ closedBall v s ∧ h*‖v-w‖ ≤ H*s*‖x-z‖ := by
  let Q := coord.toContinuousLinearMap
  let K := ‖Q‖ * (M * ‖ComplexChart.physical‖) + 1
  have kp : 0 < K := by unfold K; positivity
  refine ⟨s/K,K/s,div_pos hs kp,div_pos kp hs,?_⟩
  intro p hp h _ h1 x z hx
  let T := (CenteredCap.adapted p).tangent
  have sub : coord (CenteredCap.location p x) - coord (CenteredCap.location p z) =
      Q (T (ComplexChart.physical (x-z))) := by
    rw [← map_sub,CenteredCap.location,CenteredCap.location,CenteredCap.point,CenteredCap.point,
      add_sub_add_left_eq_sub,← map_sub,← map_sub]
    rfl
  have lip : ‖Q (T (ComplexChart.physical (x-z)))‖ ≤ K * ‖x-z‖ := by
    apply (Q.le_opNorm _).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg (x-z)))
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg Q)
    exact (T.le_opNorm _).trans (mul_le_mul hp (ComplexChart.physical.le_opNorm _)
      (norm_nonneg _) hm.le)
  constructor
  · rw [mem_closedBall,dist_comm,dist_eq_norm,sub]
    have small := hx.le.trans (mul_le_of_le_one_right (div_pos hs kp).le h1)
    exact lip.trans ((le_div_iff₀' kp).mp small)
  · rw [sub,div_mul_cancel₀ _ hs.ne']
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans lip

end Ricci5.Kummer.RealGeometry

