import Ricci5.KummerA1BiLip

/-! # Invertibility of the full space-time differential -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


theorem lift_kernel (g : smoothMap D φ) (e : z ∈ D) {w : Y}
    (p : fderiv ℝ (lift φ) z w = 0) :
    w.1 = 0 ∧ mat (jac φ) z *ᵥ (fun i => w.2 i) = 0 := by
  have h := ((g.lift e).differentiableAt (by simp)).hasFDerivAt
  have v : w.1 = 0 := by
    have r := congrArg (fun L : Y →L[ℝ] ℝ => L w)
      (h.fst.unique (hasFDerivAt_fst (𝕜:=ℝ) (p:=z)))
    change (fderiv ℝ (lift φ) z w).1 = w.1 at r
    rw [p] at r
    exact r.symm
  refine ⟨v,?_⟩
  funext i
  let π : E →L[ℝ] ℝ := EuclideanSpace.proj i
  have b : HasFDerivAt (part φ i) (π.comp ((ContinuousLinearMap.snd ℝ ℝ E).comp
      (fderiv ℝ (lift φ) z))) z := π.hasFDerivAt.comp z h.snd
  have d := total_diff (part φ i) z w
  rw [b.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,p,
    map_zero,map_zero,v,zero_mul,zero_add] at d
  simpa only [Matrix.mulVec,dotProduct,mat_apply,jac,mul_comm,Pi.zero_apply] using d.symm

theorem RegularChart.invertible (h : RegularChart S T R L a G Z A φ)
    (e : z ∈ cyl S T L) : (fderiv ℝ (lift φ) z).IsInvertible := by
  let f := (fderiv ℝ (lift φ) z).toLinearMap
  have v : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w u
    obtain ⟨l,r⟩ := lift_kernel h.jet.map e u
    have b := congrArg (Matrix.mulVec ((mat (jac φ) z)⁻¹)) r
    rw [Matrix.mulVec_mulVec,h.jleft e,Matrix.one_mulVec,Matrix.mulVec_zero] at b
    exact Prod.ext l (PiLp.ext fun i => congrFun b i)
  exact ⟨(LinearEquiv.ofInjectiveEndo f v).toContinuousLinearEquiv,rfl⟩

end Ricci5.Kummer.AxisChart
