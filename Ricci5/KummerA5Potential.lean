import Ricci5.KummerA5Lift

/-! # Zero-initial Duhamel potential, normalization and one-dimensional trace -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {p : Params} {u v : Point} {f : Fn} {M b : ℝ}

def roughFactor (p : Params) := 2 * p.gainT ^ p.α / p.a
theorem roughFactor_pos (p : Params) : 0 < roughFactor p :=
  div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos p.gain_pos _)) p.speed

theorem GlobalF.lift (e : GlobalF p f M) (d : 0 ≤ M) :
    Rough p.length p.α (roughFactor p*M) (lifted p f) := by
  have a := p.speed
  have m := p.gain_pos
  apply extend_rough p.holder (mul_nonneg (roughFactor_pos _).le d)
  · intro y j
    have w := Real.one_le_rpow p.gain_one p.holder.pos.le
    rw [abs_div,abs_of_pos a,roughFactor,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ a.le
    exact (e.sup _ (down_mem j)).trans (le_mul_of_one_le_left d (by linarith))
  intro z l y s h t k
  have g := e.osc.near p.holder d (down_mem l) (down_mem s) (mul_pos m t) (down_close p k)
  rw [←sub_div,abs_div,abs_of_pos a]
  apply (div_le_div_of_nonneg_right g a.le).trans_eq
  rw [Real.mul_rpow m.le t.le,roughFactor]; ring

def sp : ℕ → Word
  | 0 => []
  | n+1 => some 0 :: sp n

@[simp] theorem sp_degree (j : ℕ) : degree (sp j) = j := by
  induction j <;> simp [sp,cost, *]
  omega

def wave (p : Params) (f : Fn) (b : ℝ) (j : ℕ) (u : Point) :=
  piece b (lifted p f) (sp j) (up p u)
def flow (p : Params) (f : Fn) (j : ℕ) (u : Point) :=
  ∑' n, wave p f (scale p.base n) j u
def duhamel (p : Params) (f : Fn) : Jet
  | .v => flow p f 0
  | .z => flow p f 1
  | .zz => flow p f 2
  | .t => fun u => p.a * velocity p.base (lifted p f) (up p u)

theorem flow_eq (p : Params) (f : Fn) (j : ℕ) (u : Point) :
    flow p f j u = potential p.base (lifted p f) (sp j) (up p u) := rfl

theorem wave_init (d : 0 < b) (f : Fn) (p : Params) (j : ℕ) (x : ℝ) :
    wave p f b j (p.t₀,x) = 0 :=
  piece_past d (lifted_past p f) _ _ (by simp [up])

theorem flow_init (p : Params) (f : Fn) (j : ℕ) (x : ℝ) :
    flow p f j (p.t₀,x) = 0 := by
  simp only [flow,wave_init (scale_pos p.base_pos _),tsum_zero]

theorem along_up {F G : Field} (a : Along (some 0) F G) (p : Params) (t x : ℝ) :
    HasDerivAt (fun y => F (up p (t,y))) (G (up p (t,x))) x := by
  simp only [up_line]; exact a.at_line _ _

theorem flow_space (d : 0 ≤ M) (e : GlobalF p f M) (j : ℕ) (l : j ≤ 1) (t x : ℝ) :
    HasDerivAt (fun y => flow p f j (t,y)) (flow p f (j+1) (t,x)) x :=
  along_up ((e.lift d).along p.base_pos (w:=sp j) (by simpa using l) 0) p t x

theorem GlobalF.classical (e : GlobalF p f M) (d : 0 ≤ M) : Classical p (duhamel p f) := by
  refine ⟨fun t _ x => flow_space d e 0 (by decide) t x,fun t _ x =>
    flow_space d e 1 le_rfl t x,?_⟩
  intro x t h
  have clk : HasDerivAt p.clock p.a t := by
    simpa [Params.clock] using! (((hasDerivAt_id' t).sub_const p.t₀).const_mul p.a)
  have b := (e.lift d).temporal p.base_pos p.large_square (x • AxisHeat.e 0)
    _ (p.elapsed h)
  simpa only [duhamel,flow_eq,sp,up,Function.comp_def,mul_comm p.a] using!
    b.comp t clk.hasDerivWithinAt (fun _ l => p.elapsed l)

end Ricci5.Kummer.Terminal
