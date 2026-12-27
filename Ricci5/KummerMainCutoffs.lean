import Ricci5.KummerMainApertures
import Ricci5.KummerB4Zones
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Fixed smooth radial profiles for geometry, gluing and residual splitting -/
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

open Residual

def mask (x : ℝ) := Real.smoothTransition (2-2*x)

theorem mask_full {x : ℝ} (h : x ≤ 1/2) : mask x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem mask_zero {x : ℝ} (h : 1 ≤ x) : mask x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem mask_range (x : ℝ) : mask x ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

def radialMask (d : ℝ) (a : ℝ) (r : ℝ) := mask (r / a^d)

theorem smoothRadialMask (d : ℝ) {a : ℝ} (j : 0 < a) (r : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => radialMask d z.1 z.2) (a,r) := by
  unfold radialMask mask
  have g : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => z.1 ^ d) (a,r) :=
    contDiffAt_fst.rpow_const_of_ne j.ne'
  exact Real.smoothTransition.contDiffAt.comp _
    (contDiffAt_const.sub (contDiffAt_const.mul
      (contDiffAt_snd.div g (Real.rpow_pos_of_pos j d).ne')))

structure Separated (s : Setup) (C l : ℝ) : Prop extends Small s l where
  core : 1 ≤ C
  small : 4*C*s.price (1/100) 0 l ≤ 1

variable {C : ℝ}

theorem separates (s : Setup) (c : 1 ≤ C) : ∀ᶠ l in 𝓝[>] 0, s.Separated C l := by
  have a := (s.price_zero (by norm_num : (0:ℝ) < 1/100) 0).const_mul (4*C)
  rw [mul_zero] at a
  filter_upwards [s.eventually_small,a.eventually (ge_mem_nhds zero_lt_one)]
    with l h k using ⟨h,c,k⟩

namespace Separated
variable (a : s.Separated C l) (h : u ∈ s.domain)
include a h

theorem target : 4*C*s.ref l u ^ ((1:ℝ)/100) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (unweighted h a.pos (by norm_num)) (by linarith [a.core])).trans a.small

theorem gap {d e : ℝ} (k : d+1/100 ≤ e) : s.ref l u^e ≤ s.ref l u^d/2 := by
  have i := ref_pos h a.pos
  have n : s.ref l u ≤ 1 := (a.half h).trans (by norm_num)
  apply (Real.rpow_le_rpow_of_exponent_ge i n k).trans
  rw [Real.rpow_add i,div_eq_mul_one_div (s.ref l u^d) 2]
  exact mul_le_mul_of_nonneg_left ((unweighted h a.pos (by norm_num)).trans
    (a.collar.trans (by norm_num : (1:ℝ)/4 ≤ 1/2))) (by positivity)

def zone (a : s.Separated C l) (h : u ∈ s.domain) (r : ℝ) : Zone where
  A := s.ref l u
  r := r
  C := C
  χ := radialMask (43/100) (s.ref l u) r
  ι := radialMask (445/1000) (s.ref l u) r
  pos := ref_pos h a.pos
  one := (a.half h).trans (by norm_num)
  c := a.core
  small := a.target h
  full k := mask_full ((div_le_iff₀ (Real.rpow_pos_of_pos (ref_pos h a.pos) _)).mpr
    (by linarith))
  vanish k := mask_zero ((one_le_div (Real.rpow_pos_of_pos (ref_pos h a.pos) _)).mpr k)
  inside k := mask_full ((div_le_iff₀ (Real.rpow_pos_of_pos (ref_pos h a.pos) _)).mpr
    (by linarith [a.gap h (by norm_num : (445:ℝ)/1000+1/100 ≤ 46/100)]))
  outside k := mask_zero ((one_le_div (Real.rpow_pos_of_pos (ref_pos h a.pos) _)).mpr k)

theorem taper (r : ℝ) :
    (r ≤ s.ref l u^((49:ℝ)/100) → radialMask (46/100) (s.ref l u) r = 1) ∧
    (s.ref l u^((46:ℝ)/100) ≤ r → radialMask (46/100) (s.ref l u) r = 0) := by
  constructor
  · intro e
    apply mask_full
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (ref_pos h a.pos) _)]
    linarith [a.gap h (by norm_num : (46:ℝ)/100+1/100 ≤ 49/100)]
  exact fun k => mask_zero ((one_le_div (Real.rpow_pos_of_pos (ref_pos h a.pos) _)).mpr k)

end Separated

end Setup

end Ricci5.Kummer.Main
