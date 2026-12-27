import Ricci5.KummerB4Cutoff
import Ricci5.KummerB4CoefficientBounds

/-! # Apply the same scaled space-time cutoff to the coefficient before forming both shifts -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]
variable [FiniteDimensional ℝ P] {I : Type*} {d d₁ : Grid I}
variable {B : Points I → Coefficient X P} {u : Points I → Low P} {w : I → ℝ}
def tapered (η : Cutoff (Space X)) (A : Coefficient X P) : Coefficient X P :=
  (η.1 • A.val,
    slot x => η.2.1 x • A.val + η.1 • A.d x,
    slot2 x y => η.2.2.1 x y • A.val + η.2.1 x • A.d y + η.2.1 y • A.d x + η.1 • A.dd x y,
    η.2.2.2 • A.val + η.1 • A.dt)

omit [FiniteDimensional ℝ P] in
theorem tapered_zero (η : Cutoff (Space X)) : tapered η (0 : Coefficient X P) = 0 := by
  apply Prod.ext
  · exact smul_zero _
  apply Prod.ext
  · apply ContinuousLinearMap.ext; intro x
    simp [tapered,Coefficient.val,Coefficient.d]
  apply Prod.ext
  · apply ContinuousLinearMap.ext; intro x; apply ContinuousLinearMap.ext; intro y
    simp [tapered,Coefficient.val,Coefficient.d,Coefficient.dd]
  simp [tapered,Coefficient.val,Coefficient.dt]

theorem tapered_bound {η : Points I → Cutoff (Space X)} (e : H d 1 η)
    (h : H d w B) (m : ∀ i, w i ≤ 1) :
    H d w (fun i => tapered (η i) (B i)) := by
  have a : ContDiff ℝ 2 (fun p : Cutoff (Space X) × Coefficient X P => tapered p.1 p.2) := by
    simp only [tapered,Coefficient.val,Coefficient.d,Coefficient.dd,Coefficient.dt]
    apply ContDiff.prodMk (by fun_prop)
    apply ContDiff.prodMk
    · apply contDiff_clm_apply_iff.mpr; intro x
      simp only [bundle_apply]; fun_prop
    apply ContDiff.prodMk _ (by fun_prop)
    apply contDiff_clm_apply_iff.mpr; intro x
    apply contDiff_clm_apply_iff.mpr; intro y
    simp only [bundle2_apply]; fun_prop
  exact (((Nearby.refl e h.nonneg).pair (Nearby.toZero h m)).map a).dist.congr
    fun i => by simp only [tapered_zero,sub_zero]
end Weak

end Ricci5.Kummer.Residual
