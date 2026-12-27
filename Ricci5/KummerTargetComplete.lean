import Ricci5.KummerTargetNorm
import Ricci5.KummerTargetLimit
import Ricci5.KummerWeightAlgebra

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Completeness in the target norm. A pointwise cluster form is common
to all charts. The bounds for differences on Cauchy tails pass to that
same form, giving convergence in norm and retaining the full exponent. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.RealGeometry.WeightedC2
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric

variable {P : BackgroundScale} {patch : Resolved → SchauderPatch} {ν α δ : ℝ}

theorem eval_norm_le (f : WeightedC2 P patch ν α δ) (y : Resolved) (w : SurfaceTangent y) :
    ‖toForm f y w‖ ≤ Real.sqrt ((fourth P.a y)^((-ν)/2) * P.energy y w) * ‖f‖ := by
  rw [mul_comm]
  exact (weight_test_iff P ν _ (norm_nonneg f)).mp f.bound.sup y w

/-- Continuous pointwise testing of covectors in the target norm. -/
def evalCLM (y : Resolved) (w : SurfaceTangent y) : WeightedC2 P patch ν α δ →L[ℝ] ℂ :=
  let e : WeightedC2 P patch ν α δ →ₗ[ℝ] ℂ := {
    toFun f := toForm f y w
    map_add' a b := by rw [map_add]; rfl
    map_smul' t a := by rw [map_smul]; rfl }
  e.mkContinuous (Real.sqrt ((fourth P.a y)^((-ν)/2) * P.energy y w))
    (fun f => eval_norm_le f y w)

@[simp] theorem evalCLM_apply (f : WeightedC2 P patch ν α δ) (y : Resolved)
    (w : SurfaceTangent y) : evalCLM y w f = toForm f y w := rfl

theorem evalCLM_bound (P : BackgroundScale) (patch : Resolved → SchauderPatch) (ν α δ : ℝ)
    (y : Resolved) (w : SurfaceTangent y) :
    ‖(evalCLM y w : WeightedC2 P patch ν α δ →L[ℝ] ℂ)‖ ≤
      Real.sqrt ((fourth P.a y)^((-ν)/2) * P.energy y w) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun f => eval_norm_le f y w)

theorem complete (P : BackgroundScale) (patch : Resolved → SchauderPatch)
    (ν δ : ℝ) {α : ℝ} (ha : 0 < α) : CompleteSpace (WeightedC2 P patch ν α δ) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨R,_,bd⟩ := cauchySeq_bdd hu
  have h (n : ℕ) : TargetBound P patch ν α δ (R + ‖u 0‖) (toForm (u n)) := by
    apply (norm_le_iff (u n)).mp
    refine (norm_le_norm_sub_add (u n) (u 0)).trans (add_le_add ?_ le_rfl)
    simpa only [dist_eq_norm] using (bd n 0).le
  obtain ⟨l,hl,v,le,conv,_⟩ := form_cluster (fun n => (h n).sup)
  have hv := TargetBound.of_pointwise le ha h conv
  refine ⟨ofBound hv,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  rw [dist_eq_norm,norm_le_iff,map_sub,toForm_ofBound]
  apply TargetBound.of_eventually (u:=fun i => toForm (u n) - toForm (u i)) le ha
  · filter_upwards [(eventually_ge_atTop N).filter_mono le] with i hi
    rw [← map_sub,← norm_le_iff,← dist_eq_norm]
    exact (hN n hn i hi).le
  · exact fun y w => (conv y w).const_sub (toForm (u n) y w)

end Ricci5.Kummer.RealGeometry.WeightedC2
