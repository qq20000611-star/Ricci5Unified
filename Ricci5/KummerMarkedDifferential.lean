import Ricci5.KummerPeriodVariation
import Ricci5.KummerPeriodProjection

/-! A precise conditional form of B3 equation (4) on the marked
period graph. Only the integral realizing the intersection pairing
is assumed. The derivative and its normalization are proved. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace Ricci5.PeriodMoments.KummerGraph.Marking
open Ricci5.PeriodMoments.PeriodForm
variable {B : Type*} [AddCommGroup B] [Module ℝ B]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} {t V : ℝ}
  (m : Marking B)

theorem base_against (u v : Coeff) (i : Fin 3) : m.Q (m.base u) (m.plane v i)=u i := by
  rw [m.symm]
  simp [base,plane,map_sum,m.flat,m.total_flat,LinearMap.add_apply,LinearMap.smul_apply]

theorem centered (u v : Coeff) (c : ℝ) (i : Fin 3) :
    m.Q (c • m.orthogonal u) (m.plane v i)=
      m.Q (c • m.total) (m.plane v i)-m.Q (c • m.total) (m.plane u i) := by
  have e := m.period v 1 i
  rw [one_smul] at e
  rw [m.period,m.period,orthogonal,map_smul,LinearMap.smul_apply,map_add,LinearMap.add_apply,
    map_smul,LinearMap.smul_apply,m.base_against,e]
  simp only [smul_eq_mul]
  ring

theorem differential (hV : 0<V) (Ξ : ℝ → Coeff) (i : Fin 3) (f : Family μ t)
    (rep : ∀ᶠ s in 𝓝 t,
      f.period s=m.Q ((-2*Real.sqrt (2*V)/16) •
        m.orthogonal (fun j => Ξ t j/Real.sqrt (2*V)))
        (m.plane (fun j => Ξ s j/Real.sqrt (2*V)) i)) :
    HasDerivAt (fun s => Ξ s i) ((-1/2:ℝ)*(∫ x, f.integrand x ∂μ)) t := by
  apply (f.variation.2.add_const (Ξ t i)).congr_of_eventuallyEq
  filter_upwards [rep] with s h
  rw [h,m.centered,m.normalized_period hV (Ξ s),m.normalized_period hV (Ξ t),sub_add_cancel]

end Ricci5.PeriodMoments.KummerGraph.Marking
