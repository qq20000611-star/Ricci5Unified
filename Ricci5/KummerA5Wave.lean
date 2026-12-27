import Ricci5.KummerA5Packets

/-! # Spatial derivatives of every order and the telescoping defect at each heat scale -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def rim (p : Params) (f : Fn) (b : ℝ) (j : ℕ) (u : Point) :=
  p.a * ((b^j)⁻¹ * (avg b (jet R (sp j)) (lifted p f) (up p u) / μ₀))

def waveT (p : Params) (f : Fn) (b : ℝ) (j : ℕ) (u : Point) :=
  p.a * piece b (lifted p f) (none :: sp j) (up p u)

variable {p : Params} {f : Fn} {b : ℝ}

theorem rim_off (p : Params) (f : Fn) (j : ℕ) (u : Point) (h : u ∈ p.strip) :
    rim p f p.base j u = 0 := by
  have a : ∀ y, jet R (sp j) y * sample p.base (lifted p f) (up p u) y = 0 := by
    intro y
    by_cases e : y.1 ≤ 1
    · have z : jet R (sp j) y = 0 := by
        clear h
        induction j generalizing y with
        | zero => exact edge_support (.inl e)
        | succ j ih =>
          have c : HasDerivAt (fun t => jet R (sp j) (line y (dir (some 0)) t)) 0 0 :=
            (hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t => by
              dsimp only; rw [space_line]; exact ih _ e)
          exact pd_eq (bandR.all _).smooth c
      rw [z,zero_mul]
    have q := mul_lt_mul_of_pos_left (lt_of_not_ge e) (sq_pos_of_pos p.base_pos)
    have l : (up p u).1 ≤ p.base^2 := (up_mem h).2.trans p.large_square
    rw [sample,lifted_past _ _ _ (show (up p u).1 - p.base^2 * y.1 < 0 by linarith),mul_zero]
  simp [rim,avg,a]

namespace Tempered
variable (a : Tempered (lifted p f)) (d : 0 < b)
include a d

theorem wave_space (j : ℕ) (t x : ℝ) :
    HasDerivAt (fun v => wave p f b j (t,v)) (wave p f b (j+1) (t,x)) x :=
  along_up (a.piece_diff d _ _) p t x

theorem wave_time (j : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => wave p f b j (s,x)) (waveT p f b j (t,x)) t := by
  have c : HasDerivAt p.clock p.a t := by
    simpa [Params.clock] using! (((hasDerivAt_id' t).sub_const p.t₀).const_mul p.a)
  simpa only [wave,waveT,up,Function.comp_def,mul_comm p.a] using!
    ((a.piece_diff d (sp j) none).temporal (x • e 0) _).comp t c

theorem waveT_space (j : ℕ) (t x : ℝ) :
    HasDerivAt (fun v => waveT p f b j (t,v)) (waveT p f b (j+1) (t,x)) x := by
  have g := (along_up (a.piece_diff d (none::sp j) (some 0)) p t x).const_mul p.a
  rw [piece_swap b _ (some 0) none] at g
  exact g

theorem rim_space (j : ℕ) (t x : ℝ) :
    HasDerivAt (fun v => rim p f b j (t,v)) (rim p f b (j+1) (t,x)) x := by
  have u : Along (some 0) (avg b (jet R (sp j)) (lifted p f))
      (fun z => b⁻¹ * avg b (jet R (sp (j+1))) (lifted p f) z) := by
    intro z
    simpa only [sp,jet_cons,cost,pow_one] using!
      a.diff (bandR.kernel.jet (sp j)) d (some 0) z
  apply (((along_up u p t x).div_const μ₀).const_mul ((b^j)⁻¹)).const_mul p.a |>.congr_deriv
  simp only [rim,pow_succ,mul_inv]
  ring

theorem transverse_eq (i : Ix) (h : i ≠ 0) (y : Y) :
    piece b (lifted p f) (second i) y = 0 := by
  have u := a.piece_diff d [some i] (some i) y
  simp only [transverse _ _ _ _ h] at u
  exact u.unique (hasDerivAt_const _ _)
end Tempered

end Ricci5.Kummer.Terminal
