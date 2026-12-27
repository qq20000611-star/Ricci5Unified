import Ricci5.KummerEndLocalAffine
import Ricci5.KummerTestZoneEquation

/-! # The complete moment test lies strictly inside both cutoff plateaux -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.EndLocal

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude)
open Kummer.Residual
open ALE (Spin fromEuler)
open EguchiHanson EguchiHanson.AngularForms
open BoltFrame (material point)
variable [FlatShape] {v : Spin} {x y z : Space4} {a r t T S α : ℝ}

theorem radius (h : x ∈ chart 0) : radiusSq (point false x) = x 0 := by
  have q := euler_fibreSquare (ALE.to_mem (by norm_num : (0:ℝ) < 1) h)
  rw [← BoltFrame.point_north,ALE.from_to _ h] at q
  change fibreSquare (point false x) = (fromEuler 1 (ALE.toEuler (1^2) x) 0)^2 at q
  rw [ALE.from_to _ h] at q
  exact (sq_eq_sq₀ (radiusSq_nonneg _) (le_of_lt h.1)).mp ((radiusSq_square _).trans q)

omit [FlatShape] in
theorem radial (k : Mark.Band v) (m : x ∈ TestZone.sees (magnitude v)) :
    x 0 ≤ 16 * Mark.scale v := by
  have h := pow_le_pow_left₀ (ALE.rad_pos k.pos _).le m.2 2
  rw [ALE.rad_sq,mul_pow,VolumeRead.opening,Real.sq_sqrt (Real.sqrt_nonneg _)] at h
  exact (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans (by
    simpa only [Mark.scale,show (4:ℝ)^2 = 16 by norm_num] using h)

structure Core (S : ℝ) (v : Spin) (x : Space4) : Prop where
  regular : x ∈ chart 0
  small : x 0 < S
  inner : x 0 < 64 * Mark.scale v

omit [FlatShape] in
theorem core (k : Mark.Band v) (l : 256 * Mark.scale v < S)
    (m : x ∈ TestZone.sees (magnitude v)) : Core S v x :=
  ⟨m.1,by linarith [radial k m,k.scale_pos],by linarith [radial k m,k.scale_pos]⟩

omit [FlatShape] in
theorem Core.near (h : Core S v x) : ∀ᶠ z in 𝓝 x, Core S v z := by
  have e := (continuous_apply (A:=fun _ : Fin 4 => ℝ) 0).continuousAt (x:=x)
  filter_upwards [(isOpen_chart _).eventually_mem h.regular,
    e.eventually (gt_mem_nhds h.small), e.eventually (gt_mem_nhds h.inner)] with z a b c
  exact ⟨a,b,c⟩

theorem Core.locality (h : Core S v x) (s : Collar.Fits S) : point false x ∈ affineDomain :=
  CapRead.inside s (by rw [radius h.regular]; linarith [h.small,s.pos])

theorem Core.metric (h : Core S v x) (s : Collar.Fits S) (k : Mark.Band v) :
    Collar.cap S false v (point false x) = Mark.affine v (point false x) :=
  (Collar.near_bolt k s.pos (by rw [radius h.regular]; exact h.small.le)
    (by rw [radius h.regular]; exact h.inner) _).1

end Ricci5.EndLocal
