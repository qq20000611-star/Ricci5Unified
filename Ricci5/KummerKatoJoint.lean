import Ricci5.KummerKatoPhysical
import Ricci5.KummerWeightedDiagonal

/-! # Moment constraints for joint limits at the complete Eguchi–Hanson scale -/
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

variable {I : Type*} {p : Ultrafilter I} {q : Link.PointHeat one_pos c 0}

structure Moment (p : Ultrafilter I) (F : OpenChart → Columns) where
  tests : I → Fin 3 → OpenChart → Columns
  fields : I → OpenChart → Columns
  σ : ℝ
  Q : ℝ
  W : ℝ
  exponent : 0 < σ
  test_nn : 0 ≤ Q
  field_nn : 0 ≤ W
  test_lim : ∀ i, Weighted.Joint p (fun n => tests n i) (modeField 1 i)
  field_lim : Weighted.Joint p fields F
  valid : ∀ i, ∀ᶠ n in p,
    AEStronglyMeasurable (fun x => ⟪tests n i x,fields n x⟫) (chartVol one_pos) ∧
    (∀ᵐ x ∂chartVol one_pos, ‖tests n i x‖ ≤ Q/(distanceR 1 x)^4) ∧
    (∀ᵐ x ∂chartVol one_pos, ‖fields n x‖ ≤ W*(distanceR 1 x)^(-σ)) ∧
    ∫ x, ⟪tests n i x,fields n x⟫ ∂chartVol one_pos = 0

theorem sigma : SigmaCompactSpace OpenChart := by
  have o : IsOpen inside := interior_strip ▸ isOpen_interior
  let : LocallyCompactSpace OpenChart := o.locallyCompactSpace
  infer_instance

namespace Moment
def radial (v₀ : Moment p F) (i : Fin 3) : RadialMoments one_pos (modeField 1 i) F := by
  letI : SigmaCompactSpace OpenChart := sigma
  let G (n) (x) := (v₀.tests n i x,v₀.fields n x)
  have h : Weighted.Joint p G (fun x => (modeField 1 i x,F x)) := fun x =>
    (v₀.test_lim i x).prodMk_nhds (v₀.field_lim x)
  let t := h.diagonal (v₀.valid i)
  let l := t.choose
  have d := t.choose_spec
  refine ⟨fun n => v₀.tests (l n) i,fun n => v₀.fields (l n),v₀.σ,v₀.Q,v₀.W,
    v₀.exponent,v₀.test_nn,v₀.field_nn,fun n => (d.1 n).1,fun n => (d.1 n).2.1,
    fun n => (d.1 n).2.2.1,?_,?_,fun n => (d.1 n).2.2.2⟩
  · exact Eventually.of_forall fun x => continuousAt_fst.tendsto.comp (d.2 x)
  exact Eventually.of_forall fun x => continuousAt_snd.tendsto.comp (d.2 x)

end Moment

end Ricci5.Kato
