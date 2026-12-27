import Ricci5.KummerKatoClassify
import Ricci5.EguchiHansonPointObservation

/-! # Projection of the symmetric trace-free equation and classification of all three blocks -/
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

structure StaticTensor (H : FrameJet.Field) (C : ℝ) : Prop where
  regular : Nonempty (BlockField 1 H)
  equation : ∀ y ∈ regularBox 1, tensorLichnerowicz 1 H (coords y) = 0
  constant : 0 ≤ C
  decay : ∀ y ∈ regularBox 1, sizeSq H (coords y) ≤ C / y.1 ^ 2

theorem StaticTensor.block (p : StaticTensor H C) (i : Fin 3) : Static (projected H i) C := by
  obtain ⟨r⟩ := p.regular
  refine ⟨⟨r.regular one_pos i⟩,fun _ _ => Eventually.of_forall (projected_left H i),?_,p.constant,?_⟩
  · intro y m
    exact right_injective (fun j => lich_left 1 (Eventually.of_forall (projected_left H j)))
      ((r.lich one_pos m).symm.trans (p.equation _ m)) i
  intro y m
  refine le_trans ?_ (p.decay y m)
  have l (j : Fin 3) := projected_left H j (coords y)
  unfold sizeSq
  conv_rhs => rw [r.split m,rightSum,axes_sum l l]
  exact Finset.single_le_sum (f:=fun j => contract (projected H j (coords y)) (projected H j (coords y)))
    (fun j _ => contract_nonneg _) (Finset.mem_univ i)

theorem StaticTensor.classify (p : StaticTensor H C) :
    ∃ a : Fin 3 → ℝ, ∀ y ∈ regularBox 1,
      H (coords y) = ∑ i, a i • tensorMode 1 (signedAxis i) (coords y) := by
  choose a h using fun i => (p.block i).classify
  refine ⟨fun i => -a i,fun y m => ?_⟩
  rw [p.regular.some.split m,rightSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i y m,tensorAxis,right_neg,Matrix.neg_mul,Matrix.mul_smul,tensorMode,modeAmplitude,
    modeMatrix,smul_smul,neg_mul,neg_smul,one_pow,show coords y 0 = y.1 from rfl,mul_one_div]

end Ricci5.Kato
