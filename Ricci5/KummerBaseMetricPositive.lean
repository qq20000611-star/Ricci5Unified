import Ricci5.KummerBaseMetricStack

/-! # Positive definiteness is preserved by stacking and frame changes -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BaseMetric

open ProductAtlas Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open Kummer.Residual (Form Space)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
variable {M : Mark.Tensor} {v w : Spin} {x y : E} 
  {S T α t : ℝ} {z : Y}

def Definite (h : Fibre) := ∀ x : E, x ≠ 0 → 0 < value h x x

theorem definite_iff {h : Fibre} : Definite h ↔ (ProductAtlas.sq h).PosDef := by
  refine ⟨fun e => Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩,?_⟩
  · ext i j
    exact sq_sym h j i
  · intro x a
    have j : eu x ≠ 0 := fun e => a (eu.injective (e.trans (map_zero eu).symm))
    simpa only [value,eu.symm_apply_apply,Spatial.apply,star_trivial] using e _ j
  intro f x j
  exact Spatial.positive f _ (fun k => j (eu.symm.injective (k.trans (map_zero eu.symm).symm)))

theorem stack_pos (m : Mark.Symm M) (h : Mark.Positive M) : Definite (stack M) := by
  intro x hx
  rw [value_stack m]
  by_cases k : lateral x = 0
  · have e : height x ≠ 0 := by
      intro b
      apply hx
      rw [←split x,k,b]
      exact map_zero _
    rw [k,map_zero]
    simpa using mul_self_pos.mpr e
  exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (h _ k)

theorem change_pos (L : E ≃L[ℝ] E) {h : Fibre} (m : Definite h) :
    Definite (assign L.toContinuousLinearMap h) := by
  intro x e
  rw [assign_value]
  exact m _ (fun k => e (L.injective (k.trans (map_zero L).symm)))

end Ricci5.BaseMetric
