import Ricci5.KummerKatoScreenBound

/-! # Stationary trace-free rigidity with arbitrarily slow uniform decay -/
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

structure FadingTensor (H : FrameJet.Field) (C : ℝ) : Prop where
  regular : Nonempty (BlockField 1 H)
  equation : ∀ y ∈ regularBox 1, tensorLichnerowicz 1 H (coords y) = 0
  constant : 0 ≤ C
  bound : ∀ y ∈ regularBox 1, sizeSq H (coords y) ≤ C
  small : ∀ ε > 0, ∃ R : ℝ, ∀ y ∈ regularBox 1, R < y.1 → sizeSq H (coords y) ≤ ε

theorem block_size (r : BlockField 1 H) (m : y ∈ regularBox 1) :
    sizeSq H (coords y) = ∑ i, sizeSq (projected H i) (coords y) := by
  have l (j : Fin 3) := projected_left H j (coords y)
  unfold sizeSq
  conv_lhs => rw [r.split m,rightSum,axes_sum l l]

theorem FadingTensor.block (p : FadingTensor H C) (i : Fin 3) : Fading (projected H i) C := by
  obtain ⟨r⟩ := p.regular
  have j (y) (m : y ∈ regularBox 1) :
      sizeSq (projected H i) (coords y) ≤ sizeSq H (coords y) := by
    rw [block_size r m]
    exact Finset.single_le_sum (f:=fun j => sizeSq (projected H j) (coords y))
      (fun _ _ => size_nonneg _ _) (Finset.mem_univ i)
  refine ⟨⟨r.regular one_pos i⟩,fun _ _ => Eventually.of_forall (projected_left H i),
    ?_,p.constant,fun y m => (j y m).trans (p.bound y m),?_⟩
  · intro y m
    exact right_injective (fun k => lich_left 1 (Eventually.of_forall (projected_left H k)))
      ((r.lich one_pos m).symm.trans (p.equation _ m)) i
  intro ε e
  obtain ⟨R,h⟩ := p.small ε e
  exact ⟨R,fun y m a => (j y m).trans (h y m a)⟩

theorem FadingTensor.critical (p : FadingTensor H C) : StaticTensor H (3 * (64*(C+1))) := by
  have := p.constant
  refine ⟨p.regular,p.equation,by positivity,fun y m => ?_⟩
  rw [block_size p.regular.some m]
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (p.block i).critical.decay y m)).trans_eq ?_
  simp [Finset.sum_const,nsmul_eq_mul,mul_div_assoc]

end Ricci5.Kato
