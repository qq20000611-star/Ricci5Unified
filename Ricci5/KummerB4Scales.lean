import Ricci5.KummerB4Count

/-! # Dimensionless source and shell weights -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Real

structure Scale where
  a : ℝ
  s : ℝ
  L : ℝ
  ε : ℝ
  pos : 0 < a
  radius : a ≤ s
  unit : s ≤ 1
  length : 0 < L
  top : L ≤ 1
  nn : 0 ≤ ε
  small : ε ≤ 1
  slow : a^(1/100:ℝ)/L^4 ≤ 1

namespace Scale
variable (p : Scale)

def l := p.s/p.L
def m := (p.a/p.s)^(14/5:ℝ)
def cone := (p.a/p.s)^4
def ale := p.a^(117/32:ℝ)/p.s^(5/4:ℝ)
def dh := p.cone + p.ale
def shift := p.l*p.m
def D := p.dh + p.shift
def gain := p.a^(1/100:ℝ)/p.L^4
def omega := p.a^2/p.L^2/p.s^(2/5:ℝ)
def source := p.omega/p.s^2
def gauge := p.ε*p.s
def reg := p.ε*p.s^2
def slack := p.a^(3/5:ℝ)/p.L^4
def axis := p.l^2*p.m+p.gauge*p.shift
def pairBudget := p.ε + p.slack
def innerBudget := p.gain*p.omega
def tail (α β : ℝ) := p.s^(1+α+β)

theorem a1 : p.a ≤ 1 := p.radius.trans p.unit
theorem s0 : 0 < p.s := p.pos.trans_le p.radius
theorem logs : log p.s ≤ 0 := log_nonpos p.s0.le p.unit
theorem loga : log p.a ≤ 0 := log_nonpos p.pos.le p.a1
theorem logL : log p.L ≤ 0 := log_nonpos p.length.le p.top
theorem ars : log p.a ≤ log p.s := log_le_log p.pos p.radius

theorem logSlow : log p.a/100 ≤ 4 * log p.L := by
  have h := log_le_log (show 0 < p.a^(1/100:ℝ)/p.L^4 from by
    have := p.pos; have := p.length; positivity) p.slow
  rw [log_div (by have := p.pos; positivity) (by have := p.length; positivity),
    log_pow,log_rpow p.pos,log_one] at h
  norm_num at h
  linarith

end Scale

end Ricci5.Kummer.Residual
