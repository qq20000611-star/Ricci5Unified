import Ricci5.KummerMainSeed

/-! # Choice of one fixed short slab before choosing the amplitude -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion


/-- These inequalities will leave a strict positive power in both the regular
and period source estimates. -/
structure Exponents (p : Params) : Prop where
  speed : p.a = 1
  large : 1000 ≤ p.m
  small : (p.m:ℝ)*p.α < 1/100
  gain : p.β < 1/2
  narrow : p.κ ≤ 1/16

structure Setup where
  p : Params
  z : ℝ
  hz : z ∈ Ioo 0 Real.pi
  pars : Exponents p
  d : Data p hz
  C : ℝ
  B : Bounds d C
  r : ℝ
  ap : Aperture d C r
  b : ℝ
  start : p.t₀ ≤ b
  time : b < p.T
  safe : ∀ t ∈ Ico b p.T, Safe d t
  R : ℝ
  radius : R ∈ Ioc (0:ℝ) 1
  separate : 8*R < min z (Real.pi-z)
  fits : (1+p.κ^2)*R^2 ≤ p.T-b

theorem choose_setup (p : Params) (e : Exponents p) (z : ℝ) (h : z ∈ Ioo 0 Real.pi) :
    ∃ s : Setup, s.p = p ∧ s.z = z := by
  obtain ⟨d,_⟩ := (a4 p h e.speed).uniform
  obtain ⟨C,B⟩ := d.bounds
  obtain ⟨r,rp,A⟩ := aperture d B.pos
  obtain ⟨b,t,S⟩ := eventually_slab d.safe
  have v := (S b ⟨le_rfl,t⟩).mem.1
  let m := min z (Real.pi-z)
  have mp : 0 < m := lt_min h.1 (sub_pos.mpr h.2)
  let R := min 1 (min (m/16) (Real.sqrt ((p.T-b)/(1+p.κ^2))))
  have rp' : 0 < R := by have := sub_pos.mpr t; unfold R; positivity
  have i : 8*R < m := by
    have : R ≤ m/16 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have f : (1+p.κ^2)*R^2 ≤ p.T-b := by
    have a : R ≤ Real.sqrt ((p.T-b)/(1+p.κ^2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have l := pow_le_pow_left₀ rp'.le a 2
    rw [Real.sq_sqrt (div_nonneg (sub_pos.mpr t).le (by positivity))] at l
    exact (le_div_iff₀' (by positivity : 0 < 1+p.κ^2)).mp l
  exact ⟨⟨p,z,h,e,d,C,B,r,A _ rp le_rfl,b,v,t,S,R,⟨rp',min_le_left _ _⟩,i,f⟩,rfl,rfl⟩

def original : Params :=
  ⟨0,1,1,1000,1/200000,1/4,1/8,1/16,zero_lt_one,zero_lt_one,
    by decide,⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩,
    by constructor <;> norm_num,by constructor <;> norm_num⟩

theorem chosen : ∃ s : Setup, s.p = original ∧ s.z = Real.pi/2 :=
  choose_setup original ⟨rfl,le_rfl,by norm_num [original],by norm_num [original],le_rfl⟩ _
    ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩

namespace Setup
variable (s : Setup)

def slab : Params := {shorten s.p s.b s.time with R:=s.R,radius:=s.radius}
def pattern := Pattern.pair s.z s.hz
def domain (s : Setup) := {u : Point | u.1 ∈ Ico s.b s.p.T}
def ρ := σ s.p s.z
def L := scale s.p s.z s.r
def base (l : ℝ) := background s.p s.hz l
def ref (l : ℝ) := reference s.p s.hz l

theorem seed_eq (l : ℝ) : s.base l = seed s.slab s.pattern (l^2) := rfl
theorem fits_slab : Fits s.slab := s.fits
theorem in_strip : s.slab.strip ⊆ s.p.strip := shorten_mem s.time s.start

variable {s} {u : Point}
theorem mem (h : u ∈ s.domain) : u ∈ s.slab.strip := ⟨h.1,h.2.le⟩
theorem pos (h : u ∈ s.domain) : 0 < s.ρ u := σ_pos _ h.2
theorem bound (h : u ∈ s.domain) : s.ρ u ≤ 3 :=
  σ_bound _ (s.in_strip (mem h)) (s.safe _ h).small
theorem length (h : u ∈ s.domain) : 0 < s.L u := scale_pos _ s.ap.pos h.2
theorem short (h : u ∈ s.domain) : 2*s.L u ≤ 1 := s.ap.unit (s.safe _ h).toReady _
theorem fit (h : u ∈ s.domain) : 2*s.L u ≤ s.p.κ*s.ρ u :=
  s.ap.fit_gauge (s.safe _ h).toReady _
theorem length_eq (h : u ∈ s.domain) : s.L u = s.r*(s.ρ u)^2 :=
  scale_eq _ _ (s.in_strip (mem h))

end Setup

end Ricci5.Kummer.Main
