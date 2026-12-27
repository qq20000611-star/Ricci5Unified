import Ricci5.KummerKatoJoint

/-! # Rigidity of a joint limit with decaying approximate tests -/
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

theorem Moment.decay (m : Moment p F) (h : Continuous F) (x : OpenChart) :
    ‖F x‖ ≤ m.W * distanceR 1 x ^ (-m.σ) := by
  let f (x : OpenChart) := m.W * distanceR 1 x ^ (-m.σ)
  have k : Continuous f := continuous_const.mul ((radius_cont one_pos).rpow_const
    (fun x => Or.inl (zero_lt_one.trans (distanceR_gt one_pos x)).ne'))
  have e : (fun x => ‖F x‖) ≤ᵐ[chartVol one_pos] f := by
    filter_upwards [(m.radial 0).field_lim,ae_all_iff.mpr (m.radial 0).field] with x t u
    exact le_of_tendsto t.norm (Eventually.of_forall u)
  have a : (fun x => min ‖F x‖ (f x)) = fun x => ‖F x‖ :=
    Measure.eq_of_ae_eq (μ:=chartVol one_pos) (e.mono fun _ j => min_eq_left j) (h.norm.min k) h.norm
  exact min_eq_left_iff.mp (congrFun a x)

theorem Moment.vanish (m : Moment p (q.val 0 z))
    (hc : 0 < c) (p : q.Estimates σ C) (b : q.Bounded) :
    ∀ t ≤ 0, ∀ y, q.val t y = 0 := by
  have j := q.con 0 le_rfl z
  have h := fading_stationary (q.slice 0 le_rfl z) (p.stationary hc b le_rfl z)
    (m.decay j) m.exponent m.field_nn
  intro t ht y
  rw [p.constant_value hc b ht y z]
  exact physical_zero h.critical j (fun i => (m.radial i).material)

end Ricci5.Kato
