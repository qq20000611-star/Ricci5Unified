import Ricci5.KummerRenderMaterial

/-! # Phase slots in the axial direction -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Render

open Kummer.Residual Kummer.AxisHeat Balance
open HeatJet (code symbol Square)
open AtlasHeat (ds Coeff Second)
open Upgrade (slide)
variable {V X W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T α : ℝ} {z : Y} {i j k : Ix} {I J : Type*} [Fintype I] {Q : Coeff J}

variable {a : Frame (Space X) Ix} {ξ : I → Field} {R : I → Y → Data (Space X) X}
  {P : Y → Pulse X I} {Z : I → Ix → Field} {b d : Sharp (Space X)}
  {F G : Y → Data (Space X) (Form (Space X))}
  {u : Y → Space X} {w : Ix → Field} {m : Ix → Ix → Field}

def Axes (ξ : I → Field) := ∀ i : I, ∀ j : Ix, j ≠ 0 → Compensate.Still j (ξ i)

def pulse (T : ℝ) (R : I → Y → Data (Space X) X) (ξ : I → Field) (z : Y) : Pulse X I :=
  ⟨fun i => R i z,fun i => ds 0 (ξ i) z,fun i => ds 0 (ds 0 (ξ i)) z,
    fun i => AtlasHeat.rate T (ξ i) z⟩

theorem transverse {L : Field} (h : Compensate.Still i L) : ds i L = 0 := by
  funext z
  by_cases u : DifferentiableAt ℝ (AtlasHeat.slice L z.1) z.2
  · exact (spatial_rate u i).unique
      ((hasDerivAt_const (0:ℝ) (L z)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => h s z))
  simp only [ds,fderiv_zero_of_not_differentiableAt u,zero_apply,Pi.zero_apply]

namespace Axes
variable (h : Axes ξ)
include h
omit [Fintype I] in
theorem slope (i : I) (j : Ix) (z : Y) :
    ds j (ξ i) z = if j=0 then ds 0 (ξ i) z else 0 := by
  split
  · subst j; rfl
  · rename_i t
    rw [transverse (h i j t)]; rfl

omit [Fintype I] in
theorem bend (i : I) (j k : Ix) (z : Y) :
    ds k (ds j (ξ i)) z = if j=0 then
      (if k=0 then ds 0 (ds 0 (ξ i)) z else 0) else 0 := by
  by_cases s : j=0
  · subst j
    simp only [ite_true]
    split
    · subst k; rfl
    · rename_i t
      rw [transverse ((h i k t).space 0)]; rfl
  rw [transverse (h i j s),AtlasHeat.ds_zero,ite_eq_right s]; rfl

omit [Fintype I] in
theorem vertical (z : ∀ i, Z i 0 = 0) : Compensate.Vertical Z ξ := by
  intro d j
  by_cases e : j=0
  · exact Or.inl (e ▸ z d)
  exact Or.inr (fun i => h i _ e)

end Axes

end Ricci5.Render
