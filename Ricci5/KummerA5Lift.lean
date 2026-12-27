import Ricci5.KummerA5AllScales

/-! # The circle lift to the Gaussian calculus at speed one -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

namespace Params
variable (p : Params)

def length := p.a * (p.T-p.t₀)
def base := p.length + 2
def clock (t : ℝ) := p.a * (t-p.t₀)
def read (t : ℝ) := t / p.a + p.t₀
def gainT := 1 + p.a + 1/p.a
theorem length_pos : 0 < p.length := mul_pos p.speed (sub_pos.mpr p.span)
theorem base_two : 2 ≤ p.base := le_add_of_nonneg_left p.length_pos.le
theorem base_pos : 0 < p.base := lt_of_lt_of_le (by norm_num) p.base_two
theorem large_square : p.length ≤ p.base^2 := by unfold base; nlinarith [p.length_pos]
theorem gain_one : 1 ≤ p.gainT := by
  unfold gainT; have := p.speed; linarith [one_div_pos.mpr this]
theorem gain_pos : 0 < p.gainT := zero_lt_one.trans_le p.gain_one
theorem gain_speed : p.a ≤ p.gainT^2 := by
  unfold gainT; nlinarith [p.speed,one_div_pos.mpr p.speed]
theorem gain_inv : 1/p.a ≤ p.gainT^2 := by
  unfold gainT; nlinarith [p.speed,one_div_pos.mpr p.speed]
@[simp] theorem read_clock (t : ℝ) : p.read (p.clock t) = t := by
  simp [read,clock,mul_div_cancel_left₀ _ p.speed.ne']
@[simp] theorem clock_read (t : ℝ) : p.clock (p.read t) = t := by
  simp [read,clock,mul_div_cancel₀ _ p.speed.ne']
@[simp] theorem at_zero : p.clock p.t₀ = 0 := by simp [clock]
theorem elapsed {t : ℝ} (d : t ∈ p.I) : p.clock t ∈ Icc 0 p.length :=
  ⟨mul_nonneg p.speed.le (sub_nonneg.mpr d.1),mul_le_mul_of_nonneg_left
    (sub_le_sub_right d.2 _) p.speed.le⟩
theorem physical {s : ℝ} (d : s ∈ Icc 0 p.length) : p.read s ∈ p.I :=
  ⟨le_add_of_nonneg_left (div_nonneg d.1 p.speed.le),
    le_sub_iff_add_le.mp ((div_le_iff₀ p.speed).mpr (by rw [mul_comm]; exact d.2))⟩
end Params

def up (p : Params) (u : Point) : Y := (p.clock u.1,u.2 • e 0)
def down (p : Params) (y : Y) : Point := (p.read y.1,coord y.2 0)
def lifted (p : Params) (f : Fn) : Field :=
  AxisHeat.extend p.length (fun y => f (down p y) / p.a)

variable {p : Params} {z y : Y} {u v : Point} {h : ℝ}

theorem up_mem (a : u ∈ p.strip) : up p u ∈ slab p.length := p.elapsed a
theorem down_mem (a : z ∈ slab p.length) : down p z ∈ p.strip := p.physical a
@[simp] theorem coord_one (x : ℝ) : coord (x • e 0) 0 = x := by simp [coord,e]
@[simp] theorem down_up (p : Params) (u : Point) : down p (up p u) = u := by
  simp [up,down]

theorem lifted_eq (f : Fn) (a : y ∈ slab p.length) : lifted p f y = f (down p y) / p.a :=
  ext_eq _ a
theorem lifted_up (f : Fn) (a : u ∈ p.strip) : lifted p f (up p u) = f u / p.a := by
  rw [lifted_eq f (up_mem a),down_up]
theorem lifted_off (f : Fn) (a : y ∉ slab p.length) : lifted p f y = 0 := ext_out _ a
theorem lifted_past (p : Params) (f : Fn) : Past (lifted p f) := ext_past _ _

theorem up_near (p : Params) (a : Close u v h) : Near (up p u) (up p v) (p.gainT * h) := by
  constructor
  · simp only [up,←sub_smul,norm_smul,Real.norm_eq_abs,norm_e,mul_one]
    exact a.space.trans (le_mul_of_one_le_left a.nn p.gain_one)
  simp only [up,Params.clock,←mul_sub,sub_sub_sub_cancel_right,abs_mul,
    abs_of_pos p.speed,mul_pow]
  exact mul_le_mul p.gain_speed a.time (abs_nonneg _) (sq_nonneg _)

theorem down_close (p : Params) (a : Near z y h) : Close (down p z) (down p y) (p.gainT*h) := by
  constructor
  · exact (coord_le (y.2-z.2) 0).trans (a.space.trans (le_mul_of_one_le_left a.nn p.gain_one))
  simp only [down,Params.read,add_sub_add_right_eq_sub,←sub_div,abs_div,
    abs_of_pos p.speed,mul_pow]
  rw [div_eq_inv_mul,←one_div]
  exact mul_le_mul p.gain_inv a.time (abs_nonneg _) (sq_nonneg _)

theorem up_line (p : Params) (t x : ℝ) :
    up p (t,x) = line (p.clock t,0) (dir (some 0)) x := by
  simp [up,space_line]

end Ricci5.Kummer.Terminal
