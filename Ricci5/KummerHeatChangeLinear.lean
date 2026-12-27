import Ricci5.KummerHeatChangeTransition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Nonsingularity of the space-time differential from that of the spatial block -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.HeatChange

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

open Matrix

theorem map_fst (h : DifferentiableAt ℝ (moveTo φ) z) (v : Y) :
    (fderiv ℝ (moveTo φ) z v).1 = v.1 := by
  have d : HasFDerivAt (@Prod.fst ℝ E) _ z := h.hasFDerivAt.fst
  exact congrArg (fun L : Y →L[ℝ] ℝ => L v) (d.unique (hasFDerivAt_fst (𝕜:=ℝ) (p:=z)))

theorem map_block (h : DifferentiableAt ℝ (moveTo φ) z) (v : E) :
    (fderiv ℝ (moveTo φ) z (0,v)).2.ofLp = mat (jacobian φ z) *ᵥ v.ofLp := by
  have d : HasFDerivAt (vec φ) _ z := h.hasFDerivAt.snd
  funext i
  have w := proj_eval d.differentiableAt (0,v) i
  rw [d.fderiv] at w
  have r : DifferentiableAt ℝ (φ i) z := differentiableAt_euclidean.mp h.snd i
  refine w.trans ?_
  let L := fderiv ℝ (φ i) z
  have b := vec_expand (L.comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) v
  rw [mulVec,dotProduct]
  refine b.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [mat_apply,jacobian,ds_pd r]
  rfl

theorem chart_d (h : DifferentiableAt ℝ (moveTo φ) z)
    (b : Bochner.invertible (jacobian φ z)) :
    ∃ L : Y ≃L[ℝ] Y, HasFDerivAt (moveTo φ) L.toContinuousLinearMap z := by
  have e : Function.Injective (fderiv ℝ (moveTo φ) z) := by
    intro x y u
    have p : x.1 = y.1 := by rw [←map_fst h x,←map_fst h y,u]
    have l : fderiv ℝ (moveTo φ) z (0,x.2-y.2) = 0 := by
      rw [show ((0:ℝ),x.2-y.2) = x-y by ext <;> simp [p],map_sub,u,sub_self]
    have v := map_block h (x.2-y.2)
    rw [l] at v
    have t := mulVec_injective_iff_isUnit.mpr b (v.symm.trans (mulVec_zero _).symm)
    exact Prod.ext p (sub_eq_zero.mp (congrArg (WithLp.toLp 2) t))
  exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ (moveTo φ) z).toLinearMap e).toContinuousLinearEquiv,
    h.hasFDerivAt⟩

end Ricci5.HeatChange
