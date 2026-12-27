import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Continuous linear assembly of a weak zeroth- or first-order pairing. -/
noncomputable section
namespace Ricci5.Parabolic
open scoped InnerProductSpace

variable {H V E W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local instance : NormedAddCommGroup (V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (H →L[ℝ] H) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (H →L[ℝ] H) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (H →L[ℝ] V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (H →L[ℝ] V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

def weakTestAssembly (val : V →L[ℝ] H) :
    (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] V →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ H H (V →L[ℝ] ℝ))
    (((ContinuousLinearMap.compL ℝ V H ℝ).flip val).comp (show H →L[ℝ] H →L[ℝ] ℝ from innerSL ℝ))

def weakPairAssembly (val dz : V →L[ℝ] H) :
    ((H →L[ℝ] H) × (H →L[ℝ] H)) →L[ℝ] (H →L[ℝ] V →L[ℝ] ℝ) :=
  (weakTestAssembly val).comp (ContinuousLinearMap.fst ℝ (H →L[ℝ] H) (H →L[ℝ] H)) -
    (weakTestAssembly dz).comp (ContinuousLinearMap.snd ℝ (H →L[ℝ] H) (H →L[ℝ] H))

def weakSpaceAssembly (inc : E →L[ℝ] H) (out : (V →L[ℝ] ℝ) →L[ℝ] W) :
    (H →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] W) :=
  ((ContinuousLinearMap.compL ℝ E (V →L[ℝ] ℝ) W) out).comp
    ((ContinuousLinearMap.compL ℝ E H (V →L[ℝ] ℝ)).flip inc)

theorem weakTestAssembly_apply (val : V →L[ℝ] H) (P : H →L[ℝ] H) (u : H) (φ : V) :
    weakTestAssembly val P u φ=⟪P u,val φ⟫_ℝ := rfl

end Ricci5.Parabolic
