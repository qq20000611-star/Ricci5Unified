import Ricci5.KummerKatoScreenDiv

/-! # Extension of the positive-set flux over the collapsing circle -/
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

open Real (smoothTransition)
def normalTest (b : NormalTensor 1 H) (C ε : ℝ) (z : Space4) : Space4 :=
  fun i => smoothTransition (sizeSq b.tensor.val z - 2 * screen C (normalR 1 (z 0)) - ε) *
    (contract (b.tensor.val z) ((b.covariant i).val z) -
      (Pi.single 0 (screenD C (normalR 1 (z 0)) * normalSpeed (z 0)) : Space4) i)

theorem normalTest_diff (b : NormalTensor 1 H) (C ε : ℝ) (i : Fin 4) :
    ContDiff ℝ 1 (fun z => normalTest b C ε z i) := by
  have d : ContDiff ℝ 1 (fun z : Space4 => z 0) := contDiff_apply _ _ _
  have v : ContDiff ℝ 1 (fun z : Space4 => normalR 1 (z 0)) := by unfold normalR; fun_prop
  have ne (n : ℕ) (z : Space4) : normalR 1 (z 0)^n ≠ 0 :=
    pow_ne_zero _ (ShellTests.normalR_ne one_pos _)
  have k (r : ℝ) (n : ℕ) : ContDiff ℝ 1 (fun z : Space4 => r/normalR 1 (z 0)^n) :=
    contDiff_const.div (v.pow n) (ne n)
  have j : ContDiff ℝ 1 (fun z : Space4 => screen C (normalR 1 (z 0))) :=
    contDiff_const.mul ((k 4 2).sub (k 1 3))
  have l : ContDiff ℝ 1 (fun z : Space4 => screenD C (normalR 1 (z 0))) :=
    contDiff_const.mul ((k 3 4).sub (k 8 3))
  refine (rise.comp (((smooth_pair b.tensor b.tensor (by decide)).sub
    (contDiff_const.mul j)).sub contDiff_const)).mul
      ((smooth_pair b.tensor (b.covariant i) le_rfl).sub ?_)
  by_cases e : i = 0
  · simp only [e,Pi.single_eq_same]
    exact l.mul ((ShellTests.speed_lift one_pos).comp d)
  simp only [Pi.single_eq_of_ne e]
  exact contDiff_const

def normal_test (b : NormalTensor 1 H) (C ε : ℝ) :
    NormalFlux 1 (times (smoothTransition ∘ excess H C ε) (transport H C)) where
  lift := normalTest b C ε
  diff := normalTest_diff b C ε
  represents := by
    intro y m
    have q : 1 < y.1 := m.1
    have r : normalPoint 1 y 0 = normalS 1 y.1 := rfl
    have e := discRoot_factored 1 (show 0 ≤ normalS 1 y.1 from Real.sqrt_nonneg _)
    rw [normalR_S q.le] at e
    funext i
    simp only [times,excess,transport,axial,raised,variation,normalTest,
      normalSpeed,Function.comp_apply,sizeSq,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,b.tensor.agrees y m,(b.covariant i).agrees y m,r,
      normalR_S q.le,show coords y 0 = y.1 from rfl,speed,radialLength,inv_div,e]
  phi s hs t ht q hq := by
    funext i
    simp only [angularField,normalTest,sizeSq,
      b.tensor.phi s hs t ht q hq,(b.covariant i).phi s hs t ht q hq]
    rfl
  psi s hs t ht q hq := by
    funext i
    simp only [angularField,normalTest,sizeSq,
      b.tensor.psi s hs t ht q hq,(b.covariant i).psi s hs t ht q hq]
    rfl

end Ricci5.Kato
