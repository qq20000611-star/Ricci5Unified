import Ricci5.KummerA5Truncation

/-! # How far a normalized heat packet samples from a terminal event -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def spread (p : Params) := 2*(1+p.gainT)

theorem spread_pos (p : Params) : 0 < spread p := by have := p.gain_pos; unfold spread; positivity

/-- At small scales no assumptions beyond a local pointwise envelope and
one L¹ mass are used.  At large scales the same cut works with r = b. -/
structure Region (p : Params) (c ε b r : ℝ) (u : Point) : Prop where
  pos : 0 < b
  small : b ≤ r
  cap : r ≤ p.base
  box : Box p c r u
  gap : r ≤ ε ∨ r = b

def foot (p : Params) (b : ℝ) (u : Point) (y : Y) := down p (up p u - δ b y)

variable {p : Params} {u : Point} {c b r ε : ℝ} {y : Y}

theorem foot_close (p : Params) (u : Point) (y : Y) (d : 0 < b) :
    Close u (foot p b u y) (p.gainT * (b*size y)) := by
  have a : Near (up p u) (up p u - δ b y) (b*size y) := by
    constructor
    · simp only [Prod.snd_sub,δ,sub_right_comm (up p u).2 _ (up p u).2,sub_self,zero_sub,
        norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos d]
      exact mul_le_mul_of_nonneg_left (size_space y) d.le
    simp only [Prod.fst_sub,δ,sub_right_comm (up p u).1 _ (up p u).1,sub_self,zero_sub,
      abs_neg,abs_mul,abs_pow,abs_of_pos d,mul_pow]
    have e : |y.1| ≤ size y :=
      (Real.norm_eq_abs _).symm.trans_le ((norm_fst_le y).trans (le_add_of_nonneg_left zero_le_one))
    exact mul_le_mul_of_nonneg_left (e.trans (by nlinarith [size_one y])) (sq_nonneg _)
  simpa only [foot,down_up] using! down_close p a

theorem foot_early (a : u ∈ p.strip) (d : 0 < b) (s : 0 < y.1) :
    (foot p b u y).1 < p.T := by
  have m := mul_pos (sq_pos_of_pos d) s
  have v : (up p u).1 ≤ p.length := (up_mem a).2
  apply lt_of_lt_of_le _ a.2
  change p.read ((up p u).1 - b^2*y.1) < u.1
  have g : p.read ((up p u).1 - b^2*y.1) < p.read (up p u).1 :=
    add_lt_add_left (div_lt_div_of_pos_right (by linarith) p.speed) _
  exact g.trans_eq (p.read_clock _)

theorem Region.rad (g : Region p c ε b r u) : 0 < r := g.pos.trans_le g.small
theorem Region.lag (g : Region p c ε b r u) (j : foot p b u y ∈ p.strip) :
    p.ρ c (foot p b u y) ≤ 2 * (r+p.gainT*(b*size y)) :=
  (g.box.join (foot_close _ _ _ g.pos) j).rad
theorem Region.near (g : Region p c ε b r u) (j : foot p b u y ∈ p.strip)
    (t : b*size y ≤ ε) : p.ρ c (foot p b u y) ≤ spread p * ε := by
  have w : r ≤ ε := g.gap.elim id (fun e => e.trans_le
    ((le_mul_of_one_le_right g.pos.le (size_one _)).trans t))
  unfold spread
  linarith [g.lag j,mul_le_mul_of_nonneg_left t p.gain_pos.le]

theorem Region.extent (g : Region p c ε b r u) :
    r + p.gainT*(b*size y) ≤ (1+p.gainT)*r*size y := by
  have h := mul_le_mul_of_nonneg_right g.small (size_pos y).le
  linarith [le_mul_of_one_le_right g.rad.le (size_one y),mul_le_mul_of_nonneg_left h p.gain_pos.le]

theorem Region.growth (g : Region p c ε b r u) (j : foot p b u y ∈ p.strip) :
    p.ρ c (foot p b u y) ≤ spread p * r * size y := by
  unfold spread; linarith [g.lag j,g.extent (y:=y)]

end Ricci5.Kummer.Terminal
