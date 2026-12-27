import Ricci5.KummerKatoSmooth

/-! # Extension of the comparison current across the bolt and the two angular seams -/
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

def normalFlow (b : NormalTensor 1 H) (ε : ℝ) (n : ℕ) (z : Space4) : Space4 :=
  fun i => probe n (normalR 1 (z 0)) *
    (slope (weight b.tensor.val ε z) * contract (b.tensor.val z) ((b.covariant i).val z)) -
    value b.tensor.val ε z * (Pi.single 0 (probeD n (normalR 1 (z 0)) * normalSpeed (z 0)) : Space4) i

theorem normalFlow_diff (b : NormalTensor 1 H) (p : 0 < ε) (n : ℕ) (i : Fin 4) :
    ContDiff ℝ 1 (fun z => normalFlow b ε n z i) := by
  have d : ContDiff ℝ 1 (fun z : Space4 => z 0) := contDiff_apply _ _ _
  have h := smooth_root b.tensor p
  refine (((smooth_probe n).1.comp d).mul (h.2.mul
    (smooth_pair b.tensor (b.covariant i) le_rfl))).sub (h.1.mul ?_)
  by_cases e : i = 0
  · simp only [e,Pi.single_eq_same]
    exact (smooth_probe n).2.comp d
  simp only [Pi.single_eq_of_ne e]
  exact contDiff_const

def normal_flow (b : NormalTensor 1 H) (p : 0 < ε) (n : ℕ) :
    NormalFlux 1 (flow H ε n) where
  lift := normalFlow b ε n
  diff := normalFlow_diff b p n
  represents := by
    intro y m
    have q : 1 < y.1 := m.1
    have r : normalPoint 1 y 0 = normalS 1 y.1 := rfl
    have e := discRoot_factored 1 (show 0 ≤ normalS 1 y.1 from Real.sqrt_nonneg _)
    rw [normalR_S q.le] at e
    funext i
    simp only [flow,wronskian,times,velocity,axial,raised,radial,variation,normalFlow,
      normalSpeed,value,Function.comp_apply,weight,sizeSq,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,b.tensor.agrees y m,(b.covariant i).agrees y m,r,
      normalR_S q.le,show coords y 0 = y.1 from rfl,speed,radialLength,inv_div,e]
  phi s hs t ht q hq := by
    funext i
    simp only [angularField,normalFlow,value,Function.comp_apply,weight,sizeSq,
      b.tensor.phi s hs t ht q hq,(b.covariant i).phi s hs t ht q hq]
    rfl
  psi s hs t ht q hq := by
    funext i
    simp only [angularField,normalFlow,value,Function.comp_apply,weight,sizeSq,
      b.tensor.psi s hs t ht q hq,(b.covariant i).psi s hs t ht q hq]
    rfl

end Ricci5.Kato
