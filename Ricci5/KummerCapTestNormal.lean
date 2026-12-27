import Ricci5.KummerCapTestAdjoint
import Ricci5.KummerCapTestStokes

/-! # Smooth periodic normal representative of the localized current -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.CapTest

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kato Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest
variable {u v : ℝ → ℝ}

theorem lift_pair (h : NormalMatrix a H 2) (b : NormalMatrix a P n) (hn : 1 ≤ n) :
    ContDiff ℝ 1 (fun z => contract (h.val z) (b.val z)) := by
  have d (i j : Fin 4) : ContDiff ℝ 1 (fun z => h.val z i j) := (h.smooth i j).of_le (by norm_num)
  have e (i j : Fin 4) : ContDiff ℝ 1 (fun z => b.val z i j) := (b.smooth i j).of_le (by exact_mod_cast hn)
  unfold contract colDot
  fun_prop

def flow (a : ℝ) (u : ℝ → ℝ) (P H : FrameJet.Field) :=
  times (radial u) (current a P H)

def normal (p : NormalTensor a P) (h : NormalTensor a H) (d : ContDiff ℝ 1 u) :
    NormalFlux a (flow a u P H) where
  lift z i := u (normalR a (z 0)) *
    (contract (p.tensor.val z) ((h.covariant i).val z) -
      contract (h.tensor.val z) ((p.covariant i).val z))
  diff i := (d.comp (by unfold normalR; fun_prop)).mul
    ((lift_pair p.tensor (h.covariant i) le_rfl).sub (lift_pair h.tensor (p.covariant i) le_rfl))
  represents := by
    intro y m
    have q : a < y.1 := m.1
    funext i
    simp only [flow,times,Kato.radial,current,cross,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      p.tensor.agrees y m,h.tensor.agrees y m,(p.covariant i).agrees y m,(h.covariant i).agrees y m,
      show normalPoint a y 0 = normalS a y.1 from rfl,show coords y 0 = y.1 from rfl,normalR_S q.le]
  phi s hs t ht q hq := by
    funext i
    simp only [angularField,p.tensor.phi s hs t ht q hq,h.tensor.phi s hs t ht q hq,
      (p.covariant i).phi s hs t ht q hq,(h.covariant i).phi s hs t ht q hq]
    rfl
  psi s hs t ht q hq := by
    funext i
    simp only [angularField,p.tensor.psi s hs t ht q hq,h.tensor.psi s hs t ht q hq,
      (p.covariant i).psi s hs t ht q hq,(h.covariant i).psi s hs t ht q hq]
    rfl

end Ricci5.CapTest
