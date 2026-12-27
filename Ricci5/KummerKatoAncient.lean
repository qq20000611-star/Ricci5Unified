import Ricci5.KummerKatoModes

/-! # Ancient rigidity with one marked slice and no compactification hypotheses -/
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

variable {q : Link.PointHeat one_pos c 0} {tests : PhysicalTests one_pos}

theorem ancient_zero (p : q.Estimates σ C) (hc : 0 < c) (b : q.Bounded)
    (d : SliceDecay (q.val 0 z) D)
    (mom : ∀ i, MaterialLimit (chartVol one_pos) (modeField 1 i) (q.val 0 z)) :
    ∀ t ≤ 0, ∀ y, q.val t y = 0 := by
  have h := stationary_tensor (q.slice 0 le_rfl z) (p.stationary hc b le_rfl z) d
  intro t ht y
  rw [p.constant_value hc b ht y z]
  exact physical_zero h (q.con 0 le_rfl z) mom

theorem limit_decay (m : PhysicalLimit tests F) (l : 1 ≤ m.σ) (h : Continuous F) :
    SliceDecay F m.W := by
  let f (x : OpenChart) := m.W / distanceR 1 x
  have k : Continuous f := continuous_const.div (radius_cont one_pos)
    (fun x => (zero_lt_one.trans (distanceR_gt one_pos x)).ne')
  have e : (fun x => ‖F x‖) ≤ᵐ[chartVol one_pos] f := by
    filter_upwards [m.limit,ae_all_iff.mpr (m.radial 0).field] with x t u
    have g : ‖F x‖ ≤ m.W * distanceR 1 x ^ (-m.σ) :=
      le_of_tendsto t.norm (Eventually.of_forall u)
    rw [Real.rpow_neg (zero_lt_one.trans (distanceR_gt one_pos x)).le,← div_eq_mul_inv] at g
    have a := distanceR_gt one_pos x
    refine g.trans (div_le_div_of_nonneg_left m.constant (zero_lt_one.trans a) ?_)
    exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le a.le l)
  have a : (fun x => min ‖F x‖ (f x)) = fun x => ‖F x‖ :=
    Measure.eq_of_ae_eq (μ:=chartVol one_pos) (e.mono fun _ j => min_eq_left j) (h.norm.min k) h.norm
  exact fun x => min_eq_left_iff.mp (congrFun a x)

theorem physical_ancient (m : PhysicalLimit tests (q.val 0 z)) (l : 1 ≤ m.σ)
    (hc : 0 < c) (p : q.Estimates σ C) (b : q.Bounded)
    {obs : ℝ × Angle → ℝ} (cont : ContinuousOn obs strip)
    (agrees : ∀ x : OpenChart, obs x.val = ‖q.val 0 z x‖) :
    (∀ t ≤ 0, ∀ y, q.val t y = 0) ∧ ∀ x ∈ strip, obs x = 0 := by
  have h := ancient_zero p hc b (limit_decay m l (q.con 0 le_rfl z)) m.material
  refine ⟨h,fun _ u => Link.extend cont (continuousOn_const (c:=0)) (fun x m => ?_) u⟩
  rw [agrees ⟨x,m⟩,h 0 le_rfl z]
  simp

end Ricci5.Kato
