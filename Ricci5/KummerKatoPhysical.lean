import Ricci5.KummerKatoFading

/-! # Removing the compactification and all additional decay assumptions from the ancient test -/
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

theorem physical_decay (m : PhysicalLimit tests F) (h : Continuous F) (x : OpenChart) :
    ‖F x‖ ≤ m.W * distanceR 1 x ^ (-m.σ) := by
  let f (x : OpenChart) := m.W * distanceR 1 x ^ (-m.σ)
  have k : Continuous f := continuous_const.mul ((radius_cont one_pos).rpow_const
    (fun x => Or.inl (zero_lt_one.trans (distanceR_gt one_pos x)).ne'))
  have e : (fun x => ‖F x‖) ≤ᵐ[chartVol one_pos] f := by
    filter_upwards [m.limit,ae_all_iff.mpr (m.radial 0).field] with x t u
    exact le_of_tendsto t.norm (Eventually.of_forall u)
  have a : (fun x => min ‖F x‖ (f x)) = fun x => ‖F x‖ :=
    Measure.eq_of_ae_eq (μ:=chartVol one_pos) (e.mono fun _ j => min_eq_left j) (h.norm.min k) h.norm
  exact min_eq_left_iff.mp (congrFun a x)

theorem fading_stationary (s : Link.HeatSlice one_pos c F A B)
    (p : ∀ y ∈ regularBox 1, tensorLichnerowicz 1 (sliceMatrix one_pos F) (coords y) = 0)
    (d : ∀ x, ‖F x‖ ≤ D * distanceR 1 x ^ (-σ)) (u : 0 < σ) (w : 0 ≤ D) :
    FadingTensor (sliceMatrix one_pos F) (D^2) := by
  have l (y) (m : y ∈ regularBox 1) :
      sizeSq (sliceMatrix one_pos F) (coords y) ≤ (D*y.1^(-σ))^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (d (toOpen one_pos y)) 2
    rw [distanceR_pull one_pos m] at h
    rw [sizeSq,sliceMatrix,adapted_inner,real_inner_self_eq_norm_sq]
    exact h
  refine ⟨⟨⟨s.normal,fun y m => traceFree_block (s.symmetric y m) (s.trace y m)⟩⟩,
    p,sq_nonneg _,fun y m => (l y m).trans ?_,?_⟩
  · have r : 1 < y.1 := m.1
    have := zero_lt_one.trans r
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right w
      (Real.rpow_le_one_of_one_le_of_nonpos r.le (neg_nonpos.mpr u.le))) 2
  intro ε e
  have t := ((tendsto_rpow_neg_atTop u).const_mul D).pow 2
  norm_num at t
  obtain ⟨R,k⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds e))
  exact ⟨R,fun y m j => (l y m).trans (k _ j.le).le⟩

theorem decay_zero (m : PhysicalLimit tests (q.val 0 z))
    (hc : 0 < c) (p : q.Estimates σ C) (b : q.Bounded) :
    ∀ t ≤ 0, ∀ y, q.val t y = 0 := by
  have j := q.con 0 le_rfl z
  have h := fading_stationary (q.slice 0 le_rfl z) (p.stationary hc b le_rfl z)
    (physical_decay m j) m.exponent m.constant
  intro t ht y
  rw [p.constant_value hc b ht y z]
  exact physical_zero h.critical j m.material

theorem point_rigidity (m : PhysicalLimit tests (q.val 0 z))
    (hc : 0 < c) (p : q.Estimates σ C) (b : q.Bounded)
    {obs : ℝ × Angle → ℝ} (cont : ContinuousOn obs strip)
    (agrees : ∀ x : OpenChart, obs x.val = ‖q.val 0 z x‖) :
    (∀ t ≤ 0, ∀ y, q.val t y = 0) ∧ ∀ x ∈ strip, obs x = 0 := by
  have h := decay_zero m hc p b
  refine ⟨h,fun _ u => Link.extend cont (continuousOn_const (c:=0)) (fun x m => ?_) u⟩
  rw [agrees ⟨x,m⟩,h 0 le_rfl z]
  simp

end Ricci5.Kato
