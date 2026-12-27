import Ricci5.KummerMainLiftBounds
import Ricci5.KummerMainWeighted

/-! # The signed heat corrector for each component of the seed -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Drift
variable {p : Params} {b : Pattern} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi}
  {c q r t M N : ℝ} {U V : Jet} {u v : Point}

def orient (z c : ℝ) : ℝ := if c = z then 1 else -1

theorem orient_plus (z : ℝ) : orient z z = 1 := by simp [orient]
theorem orient_minus (h : z ∈ Ioo 0 Real.pi) : orient z (-z) = -1 := by
  have e : -z ≠ z := by linarith [h.1]
  simp [orient,e]

theorem orient_odd {B : Fn} (h : oddOn p B) (e : (Pattern.pair z hz).atEvent c) :
    B (p.T,c) * orient z c = B (p.T,z) := by
  change c = z ∨ c = -z at e
  rcases e with rfl|rfl
  · rw [orient_plus,mul_one]
  rw [orient_minus hz]
  change B (flip (p.T,z))*_ = _
  rw [h _ p.last]; ring

def background (p : Params) (b : Pattern) : Setup.Triple :=
  ![bundle p (seedHeat p b 0),bundle p (seedHeat p b 1),0]

def leadingJet (p : Params) (hz : z ∈ Ioo 0 Real.pi) : Setup.Triple :=
  ![coefficient p z • correction p (.pair z hz),0,0]

theorem unit_regular (p : Params) (b : Pattern) (i : Fin 2) :
    Regular p b (bundle p (seedHeat p b i)) p.n := by
  simpa only [seed,one_smul] using seed_regular p b 1 i

theorem first_order (p : Params) (e : (Pattern.pair z hz).atEvent c) :
    ∃ M : ℝ, 0 ≤ M ∧ LocalF p c ((bundle p (seedHeat p (.pair z hz) 0)) .z -
      orient z c • heat p (coefficient p z • correction p (.pair z hz))) p.n M := by
  have k := (derivative (seed_smooth p (.pair z hz) 0)).sub
    ((profile_smooth p (.pair z hz)).smul (coefficient p c))
  obtain ⟨M,m,b⟩ := k.local_order (leading p e) (by have := p.n_ge; omega)
  have x : orient z c * coefficient p z = coefficient p c := by
    change c = z ∨ c = -z at e
    rcases e with rfl|rfl
    · rw [orient_plus,one_mul]
    rw [orient_minus hz,coefficient,coefficient,Real.sin_neg]
    ring
  rw [heat_smul,correction_heat,smul_smul,x]
  exact ⟨2*M,by positivity,fun _ i =>
    (b i).value i.pos m (rect_cyl _ _ _) k.classical⟩

theorem second_order (p : Params) (e : b.atEvent c) :
    ∃ M : ℝ, 0 ≤ M ∧ LocalF p c ((bundle p (seedHeat p b 1)) .z) p.n M := by
  have k := derivative (seed_smooth p b 1)
  obtain ⟨M,m,d⟩ := k.local_order (higher p e) (by have := p.n_ge; omega)
  exact ⟨2*M,by positivity,fun _ i => (d i).value i.pos m (rect_cyl _ _ _) k.classical⟩

structure Model (p : Params) (hz : z ∈ Ioo 0 Real.pi) (U V : Jet) : Prop where
  regular : Regular p (.pair z hz) U p.n
  caloric : heat p U = 0
  lift : Regular p (.pair z hz) V p.k
  order : ∀ c, (Pattern.pair z hz).atEvent c → ∃ M : ℝ, 0 ≤ M ∧
    LocalF p c (U .z - orient z c • heat p V) p.n M

theorem regular_zero (p : Params) (b : Pattern) (q : ℝ) : Regular p b 0 q :=
  (Readings.zero p b q).regular

theorem models (p : Params) (hz : z ∈ Ioo 0 Real.pi) (i : Fin 3) :
    Model p hz (background p (.pair z hz) i) (leadingJet p hz i) := by
  fin_cases i
  · exact ⟨unit_regular _ _ 0,heat_bundle _ _,(correction_regular _ _).smul _,
      fun _ e => first_order _ e⟩
  · change Model _ _ (bundle p (seedHeat p (.pair z hz) 1)) 0
    refine ⟨unit_regular _ _ 1,heat_bundle _ _,regular_zero _ _ _,fun c e => ?_⟩
    have : heat p 0 = 0 := by ext; simp [heat]
    rw [this,smul_zero,sub_zero]
    exact second_order p e
  · change Model _ _ 0 0
    have h : heat p 0 = 0 := by ext; simp [heat]
    refine ⟨regular_zero _ _ _,h,regular_zero _ _ _,fun c _ => ?_⟩
    rw [h,smul_zero,sub_zero]
    exact ⟨0,le_rfl,fun _ _ => Source.zero _ _ _ _⟩

end Drift

end Ricci5.Kummer.Main
