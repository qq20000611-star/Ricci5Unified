import Ricci5.KummerKatoBlocks

/-! # Identification with the three physical period modes in the material chart -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest
variable {u v : ℝ → ℝ}

open Ricci5.PeriodMoments.QuaternionFrame CapMoments
variable {A B F : OpenChart → Columns} {c σ z : ℝ} {J : BlockField 1 H}

def SliceDecay (F : OpenChart → Columns) (D : ℝ) : Prop :=
  ∀ x, ‖F x‖ ≤ D / distanceR 1 x

theorem stationary_tensor (s : Link.HeatSlice one_pos c F A B)
    (p : ∀ y ∈ regularBox 1, tensorLichnerowicz 1 (sliceMatrix one_pos F) (coords y) = 0)
    (d : SliceDecay F D) : StaticTensor (sliceMatrix one_pos F) (D^2) := by
  refine ⟨⟨⟨s.normal,fun y m => traceFree_block (s.symmetric y m) (s.trace y m)⟩⟩,
    p,sq_nonneg _,?_⟩
  intro y m
  have h := pow_le_pow_left₀ (norm_nonneg _) (d (toOpen one_pos y)) 2
  rw [div_pow,distanceR_pull one_pos m] at h
  rw [sizeSq,sliceMatrix,adapted_inner,real_inner_self_eq_norm_sq]
  exact h

theorem physical_span (p : StaticTensor (sliceMatrix one_pos F) C) :
    ∃ a : Fin 3 → ℝ, ∀ x, F x = ∑ i, a i • modeField 1 i x := by
  obtain ⟨a,h⟩ := p.classify
  refine ⟨a,fun x => ?_⟩
  let y : EulerShell := (Link.radial 1 x.val.1,x.val.2)
  have m : y ∈ regularBox 1 := ⟨radial_gt one_pos x.property.1,x.property.2⟩
  have e : toOpen one_pos y = x := by
    apply Subtype.ext
    rw [toOpen_eq one_pos m]
    simp [y,pull,shrink_radial one_pos x.property.1]
  have j := h y m
  rw [sliceMatrix,show euler (coords y) = y from rfl,e] at j
  apply adapted_injective (coords y 3)
  rw [j,adapted_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adapted_smul]
  have q := projected_mode 1 (coords y) i
  rw [one_pow,one_smul] at q
  exact congrArg (a i • ·) q.symm

theorem physical_zero (p : StaticTensor (sliceMatrix one_pos F) C) (cont : Continuous F)
    (mom : ∀ i, MaterialLimit (chartVol one_pos) (modeField 1 i) F) : F = 0 :=
  material_kernel_zero cont (physical_span p) mom

end Ricci5.Kato
