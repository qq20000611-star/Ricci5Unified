import Ricci5.KummerBoltFrameAgree
import Ricci5.KummerCapTestFeedback

/-! # Global regularity needed by the compactly supported Green test -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltFrame

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet Matrix
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate
variable {a r s t w : ℝ} {x y z v : Space4} {p j : C2} {d : Bool} {i : Fin 4}

open EguchiHanson.Link PeriodForm
variable {n : ℕ} {u : EulerShell} {Z : FrameJet.Field}

variable {F : Probe} {j : Fin 4}

open Kummer.Residual
variable {H : Bool → C2 → Form C2} {A : C2 → Form C2} {ξ : ALE.Spin}
  {Q : Space4 → Mat4}

variable [FlatShape]

structure Classical (H : Bool → C2 → Form C2) : Prop where
  overlap : Match H
  regular : ∀ d, ContDiff ℝ 2 (H d)
  symm : ∀ d p, Mark.Symm (H d p)

theorem Classical.deck (q : Classical H) (k : Mark.Band ξ) :
    CapTest.Deck (Mark.scale ξ) (material H) := by
  have h := k.scale_pos
  constructor
  · exact ⟨⟨represent h (tensor_smooth q.regular) (tensor_agrees h q.overlap),
      fun i => represent h (sample_smooth k q.regular i)
        (sample_agrees h k k.sq.symm q.overlap q.regular i)⟩⟩
  intro x m
  refine ⟨material_smooth (q.regular false) m,Eventually.of_forall fun y u v => ?_⟩
  rw [material_at,material_at,q.symm false]

theorem adapted (e : Match H) {b : ℝ} (p : 0 < b) (m : x ∈ chart 0) (d : Bool) :
    CapTest.adapt b (material H) x = inspect (tensor H) d (ALE.rad b (x 0)) x := by
  let r := Real.sqrt b
  have k : 0 < r := Real.sqrt_pos.mpr p
  have h := ALE.to_mem k m
  have t := tensor_agrees k e _ h d
  rw [CapTest.coordinates k h,CapTest.frame,Function.comp_apply,ALE.from_to r m,
    show r^2=b from Real.sq_sqrt p.le] at t
  exact t.symm

end Ricci5.BoltFrame
