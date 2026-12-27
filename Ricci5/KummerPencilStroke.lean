import Ricci5.KummerBalancePhase
import Ricci5.KummerRelabelNatural
import Ricci5.KummerB4TimeScale
import Ricci5.KummerFoliationMetric

/-! # Canonical quadratic representatives of the two-jet of the period -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

open Kummer.Residual
open ALE (Spin)
variable {X W E D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {p : Space X} {t r s : ℝ}

abbrev Stroke := Spin × Spin × Spin × Spin
namespace Stroke
variable (u : Stroke)

def value := u.1
def slope := u.2.1
def bend := u.2.2.1
def speed := u.2.2.2

def curve (z : ℝ) := u.value + z • u.slope + (z^2/2) • u.bend
def tangent (z : ℝ) := u.slope + z • u.bend
def clock (t : ℝ) := u.value + t • u.speed
def still : Stroke := (u.value,0,0,0)
def dilate (r : ℝ) : Stroke := (u.value,r • u.slope,r^2 • u.bend,r^2 • u.speed)
def zoom (r : ℝ) : Stroke := r • u

@[simp] theorem at_zero : u.curve 0 = u.value := by simp [curve]
@[simp] theorem slope_zero : u.tangent 0 = u.slope := by simp [tangent]
@[simp] theorem clock_zero : u.clock 0 = u.value := by simp [clock]

theorem curve_rate (z : ℝ) : HasDerivAt u.curve (u.tangent z) z := by
  have k := (((hasDerivAt_id' z).pow 2).div_const 2).smul_const u.bend
  have m := ((hasDerivAt_id' z).smul_const u.slope).const_add u.value
  have e : (↑(2:ℕ) * z ^ (2 - 1 : ℕ) * 1 / 2) = z := by norm_num
  rw [e] at k
  rw [one_smul] at m
  exact m.add k

theorem slope_rate (z : ℝ) : HasDerivAt u.tangent u.bend z := by
  have h := ((hasDerivAt_id' z).smul_const u.bend).const_add u.slope
  rw [one_smul] at h
  exact h

theorem time_rate (z : ℝ) : HasDerivAt u.clock u.speed z := by
  have h := ((hasDerivAt_id' z).smul_const u.speed).const_add u.value
  rw [one_smul] at h
  exact h

theorem stretch (z r : ℝ) : (u.dilate r).curve z = u.curve (r*z) := by
  simp only [curve,dilate,slope,bend,value,smul_smul]
  module

theorem stretch_rate (z r : ℝ) : (u.dilate r).tangent z = r • u.tangent (r*z) := by
  simp only [tangent,dilate,slope,bend]
  module

theorem stretch_time (t r : ℝ) : (u.dilate r).clock t = u.clock (r^2*t) := by
  simp only [clock,dilate,speed,value]
  module
end Stroke

end Ricci5.Pencil
