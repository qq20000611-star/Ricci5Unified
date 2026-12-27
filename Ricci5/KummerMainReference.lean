import Ricci5.KummerMainSetup

/-! # Sharp uniform powers of the actual finite Fourier family -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

theorem base0 (s : Setup) (l : ℝ) : s.base l = corrected (l^2) (0 : Errors s.p s.pattern) :=
  seed_base _ _ _

theorem reference_sq (s : Setup) (l : ℝ) (u : Point) : s.ref l u ^ 2 = mag (s.base l) u :=
  ref_sq _ _ _ _

theorem reference_mul (s : Setup) (a : 0 ≤ l) (u : Point) :
    s.ref l u = l * s.ref 1 u := ref_scale _ _ a _

theorem seed_lo (h : u ∈ s.domain) :
    s.d.floor * s.ρ u ^ s.p.k ≤ mag (s.base 1) u := by
  unfold base
  rw [seed_unit]
  exact (s.safe u.1 h).lower (by simpa using s.d.pos.le) u.2

theorem seed_hi (h : u ∈ s.domain) :
    mag (s.base 1) u ≤ 2*s.C*s.ρ u ^ s.p.n := by
  unfold base
  rw [seed_unit]
  exact ((s.B.here (s.safe _ h).toReady (by simpa using s.d.pos.le) u.2).nat
    (cyl_self (s.in_strip (mem h)) (mul_pos s.p.aperture.1 (pos h)))).1

theorem reference_lower (h : u ∈ s.domain) (a : 0 ≤ l) :
    Real.sqrt s.d.floor*l*s.ρ u^((s.p.m:ℝ)+1/2) ≤ s.ref l u := by
  have e := Real.sqrt_le_sqrt (seed_lo h)
  rw [Real.sqrt_mul s.d.floor_pos.le,sqrt_k s.p (pos h).le] at e
  rw [s.reference_mul a,mul_comm _ l,mul_assoc]
  exact mul_le_mul_of_nonneg_left e a

theorem reference_upper (h : u ∈ s.domain) (a : 0 ≤ l) :
    s.ref l u ≤ Real.sqrt (2*s.C)*l*s.ρ u^s.p.m := by
  have e := Real.sqrt_le_sqrt (seed_hi h)
  rw [Real.sqrt_mul (mul_nonneg (by norm_num) s.B.pos.le),sqrt_n s.p (pos h).le] at e
  rw [s.reference_mul a,mul_comm _ l,mul_assoc]
  exact mul_le_mul_of_nonneg_left e a

theorem ref_pos (h : u ∈ s.domain) (a : 0 < l) : 0 < s.ref l u :=
  (mul_pos (mul_pos (Real.sqrt_pos.mpr s.d.floor_pos) a)
    (Real.rpow_pos_of_pos (pos h) _)).trans_le (reference_lower h a.le)

theorem reference_floor (h : u ∈ s.domain) (a : 0 < l) :
    s.d.floor*l^2*s.ρ u^s.p.k ≤ s.ref l u^2 := by
  rw [s.reference_mul a.le,mul_pow,s.reference_sq,mul_comm _ (l^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (seed_lo h) (sq_nonneg _)

theorem normalized (h : u ∈ s.domain) (a : 0 < l) :
    Normalized s.p s.z s.r (s.base l) u := by
  rw [s.base0]
  exact s.ap.normalized s.B (s.safe u.1 h) (sq_pos_of_pos a)
    (by unfold pattern; rw [norm_zero]; exact mul_nonneg s.d.pos.le (sq_nonneg _)) u.2

theorem ref_full (h : u ∈ s.domain) (a : 0 < l) (i) :
    Full (cyl s.slab u (2*s.L u)) (s.base l i) s.p.α 0 (s.L u) (3*s.ref l u^2) := by
  rw [reference_sq]
  exact ((normalized h a).control.norm.full i).restrict (shorten_cyl s.time s.start _ _)

theorem compare (h : u ∈ s.domain) (a : 0 < l) (c : Close u v (s.L u)) (j : v.1 ≤ u.1) :
    s.L u/2 ≤ s.L v ∧ s.L v ≤ 2*s.L u ∧
    s.ref l u/2 ≤ s.ref l v ∧ s.ref l v ≤ 2*s.ref l u :=
  (normalized h a).compare v c j

theorem core_limit (s : Setup) (a : 0 < l) {c : ℝ} (y : s.pattern.atEvent c) :
    Tendsto (fun t => s.ref l (t,c)) (𝓝[<] s.p.T) (𝓝 0) := by
  have g : Tendsto (fun t => s.ρ (t,c)) (𝓝[<] s.p.T) (𝓝 0) := by
    have q : q s.z c = 0 := by
      rcases y with rfl|rfl <;> simp [q,pattern,Pattern.center]
    have u := ((continuous_const (y:=s.p.T)).sub continuous_id).sqrt.tendsto s.p.T
    simpa [ρ,σ,q] using u.mono_left (nhdsWithin_le_nhds (s:=Iio s.p.T))
  have e : ∀ᶠ t in 𝓝[<] s.p.T, t ∈ Ico s.b s.p.T := Ico_mem_nhdsLT s.time
  have u := (g.pow s.p.m).const_mul (Real.sqrt (2*s.C)*l)
  rw [zero_pow (by have := s.p.order; omega : s.p.m ≠ 0),mul_zero] at u
  exact squeeze_zero' (e.mono fun t i => (ref_pos (s:=s) (u:=(t,c)) i a).le)
    (e.mono fun t i => reference_upper (s:=s) (u:=(t,c)) i a.le) u

end Setup

end Ricci5.Kummer.Main
