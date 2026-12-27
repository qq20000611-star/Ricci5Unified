import Ricci5.KummerMagnifyLine

/-! # Two independent scale factors for the space-time variables and the phase -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Magnify

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {x : X} {p : Space X} {t r : ℝ} {u : Stroke} {b : Spin} {H K : Sheet X}
    {ι : Type*} [Fintype ι] {a : Frame (Space X) ι}
    {h g : Jet (Space X)} {y z : Space X}
variable {s : ℝ} {w : Stroke}

structure Related (r s : ℝ) (u w : Stroke) : Prop where
  val : s • w.value = u.value
  slope : s • w.slope = r • u.slope
  bend : s • w.bend = r^2 • u.bend
  speed : s • w.speed = r^2 • u.speed

theorem adjust (u : Stroke) (r : ℝ) (h : s ≠ 0) :
    Related r s u (s⁻¹ • u.dilate r) := by
  constructor
  · exact smul_inv_smul₀ h u.value
  · exact smul_inv_smul₀ h (r • u.slope)
  · exact smul_inv_smul₀ h (r^2 • u.bend)
  · exact smul_inv_smul₀ h (r^2 • u.speed)

namespace Related
variable (d : Related r s u w)
include d

theorem path (a : ℝ) : s • w.curve a = u.curve (r*a) := by
  rw [←Stroke.stretch,Stroke.curve,Stroke.curve,smul_add,smul_add,smul_comm s a,
    smul_comm s (a^2/2),d.val,d.slope,d.bend]
  rfl

theorem tangent (a : ℝ) : s • w.tangent a = r • u.tangent (r*a) := by
  rw [←Stroke.stretch_rate,Stroke.tangent,Stroke.tangent,smul_add,smul_comm s a,d.slope,d.bend]
  rfl

theorem clock (a : ℝ) : s • w.clock a = u.clock (r^2*a) := by
  rw [←Stroke.stretch_time,Stroke.clock,Stroke.clock,smul_add,smul_comm s a,d.val,d.speed]
  rfl

theorem still : Related r s u.still w.still := by
  constructor
  · exact d.val
  all_goals simp [Stroke.still,Stroke.slope,Stroke.bend,Stroke.speed]

end Related

structure Matches (r s : ℝ) (H K : Sheet X) (b : Spin) (x : X) : Prop where
  pos : 0 < r
  metric : ∀ᶠ q in 𝓝 (b,x), H.metric q = K.metric (s • q.1,r • q.2)
  lift : ∀ᶠ q in 𝓝 (b,x), ∀ v, r • H.lift q v = K.lift (s • q.1,r • q.2) (s • v)

end Ricci5.Magnify
