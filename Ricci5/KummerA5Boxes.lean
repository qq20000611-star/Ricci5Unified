import Ricci5.KummerA5Strip

/-! # Terminal boxes and the actual backward cylinders of the weighted spaces -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

structure Box (p : Params) (c r : ℝ) (u : Point) : Prop where
  mem : u ∈ p.strip
  space : |u.2-c| ≤ r
  past : p.T-u.1 ≤ r^2

def patch (p : Params) (c r : ℝ) := {u : Point | Box p c r u}

structure Centre (p : Params) (c : ℝ) (u : Point) : Prop where
  mem : u ∈ p.strip
  pos : 0 < p.ρ c u
  small : p.ρ c u < p.R

/-- Restriction to the original strip is redundant for the small radii of A4 and A5. -/
def cyl (p : Params) (u : Point) (h : ℝ) :=
  {v ∈ p.strip | |v.2-u.2| < h ∧ 0 ≤ u.1-v.1 ∧ u.1-v.1 ≤ h^2}

def window (p : Params) (c : ℝ) (u : Point) := cyl p u (p.κ * p.ρ c u)

variable {p : Params} {u v : Point} {c r s : ℝ}

theorem Box.inc (a : Box p c r u) (b : r ≤ s) : Box p c s u :=
  ⟨a.mem,a.space.trans b,a.past.trans
    (pow_le_pow_left₀ ((abs_nonneg _).trans a.space) b _)⟩
theorem Box.sub : patch p c r ⊆ p.strip := fun _ a => a.mem
theorem Box.event (p : Params) (c : ℝ) (d : 0 ≤ r) : Box p c r (p.T,c) :=
  ⟨p.last,by simpa,by simp [sq_nonneg]⟩
theorem Box.time (a : Box p c r u) : |u.1-p.T| ≤ r^2 := by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr a.mem.2)]; exact a.past
theorem Box.near (a : Box p c r u) : Close (p.T,c) u r := ⟨a.space,a.time⟩
theorem Box.of_near (d : u ∈ p.strip) (h : Close (p.T,c) u r) : Box p c r u :=
  ⟨d,h.space,(le_abs_self _).trans ((abs_sub_comm _ _).trans_le h.time)⟩
theorem Box.of_mem (c : ℝ) (d : u ∈ p.strip) : Box p c (p.ρ c u) u :=
  ⟨d,Params.dx c d,Params.dt c d⟩
theorem Box.rad (a : Box p c r u) : p.ρ c u ≤ 2*r := by
  have b := a.space
  have e := (abs_nonneg _).trans b
  apply Real.sqrt_le_iff.mpr
  have l := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at l
  exact ⟨by linarith,by nlinarith [a.past]⟩
theorem Box.join (a : Box p c r u) (b : Close u v s) (d : v ∈ p.strip) :
    Box p c (r+s) v := .of_near d (a.near.join b)
theorem Box.pair (a : Box p c r u) (b : Box p c r v) : Close u v (2*r) := by
  rw [two_mul]; exact a.near.symm.join b.near
theorem Box.corner (a : Box p c r u) (b : Box p c r v) : Box p c r (u.1,v.2) :=
  ⟨a.mem,b.space,a.past⟩

theorem Centre.self (a : Centre p c u) : u ∈ window p c u := by
  refine ⟨a.mem,?_,by simp,by simp [sq_nonneg]⟩
  simpa only [sub_self,abs_zero] using mul_pos p.aperture.1 a.pos

theorem cyl_close (a : v ∈ cyl p u r) : Close u v r := by
  refine ⟨a.2.1.le,?_⟩
  rw [abs_sub_comm,abs_of_nonneg a.2.2.1]; exact a.2.2.2

theorem Centre.box (a : Centre p c u) : window p c u ⊆ patch p c (2*p.ρ c u) := by
  intro v hv
  apply ((Box.of_mem c a.mem).join (cyl_close hv) hv.1).inc
  rw [two_mul]; exact add_le_add le_rfl (mul_le_of_le_one_left a.pos.le p.aperture.2)

theorem Centre.dup (a : Centre p c u) : p.ρ c u ≤ 1 :=
  a.small.le.trans p.radius.2

theorem flip_ρ (p : Params) (c : ℝ) (u : Point) : p.ρ (-c) (flip u) = p.ρ c u := by
  unfold Params.ρ flip
  dsimp only
  congr 1; ring

theorem Centre.flip (a : Centre p c u) : Centre p (-c) (Terminal.flip u) :=
  ⟨a.mem,by rw [flip_ρ]; exact a.pos,by rw [flip_ρ]; exact a.small⟩
theorem flip_window (a : v ∈ window p c u) : flip v ∈ window p (-c) (flip u) := by
  rw [window,flip_ρ]
  exact ⟨a.1,by simpa only [flip,sub_neg_eq_add,neg_add_eq_sub,abs_sub_comm u.2 v.2]
    using a.2.1,a.2.2⟩

theorem cyl_unclipped (h : Centre p c u) (a : (1+p.κ^2)*p.R^2 ≤ p.T-p.t₀)
    (b : |v.2-u.2| < p.κ * p.ρ c u) (s : 0 ≤ u.1-v.1)
    (t : u.1-v.1 ≤ (p.κ * p.ρ c u)^2) : v ∈ window p c u := by
  refine ⟨⟨?_,by linarith [h.mem.2]⟩,b,s,t⟩
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.pos.le h.small.le 2)
    (show 0 ≤ 1+p.κ^2 by positivity)
  rw [mul_pow] at t
  linarith [Params.dt c h.mem]

end Ricci5.Kummer.Terminal
