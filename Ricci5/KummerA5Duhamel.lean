import Ricci5.KummerA5Reflection

/-! # Periodic zero-initial solver with uniqueness and reflection -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {p : Params} {f : Fn} {M : ℝ}

theorem lifted_period (a : periodic p f) (b t x : ℝ) (y : Y) :
    sample b (lifted p f) (up p (t,x+2*Real.pi)) y =
    sample b (lifted p f) (up p (t,x)) y := by
  have e : up p (t,x+2*Real.pi)-δ b y ∈ slab p.length ↔
      up p (t,x)-δ b y ∈ slab p.length := Iff.rfl
  unfold sample
  by_cases j : up p (t,x)-δ b y ∈ slab p.length
  · rw [lifted_eq f (e.mpr j),lifted_eq f j]
    simp only [down,up,Prod.fst_sub,Prod.snd_sub,coord,PiLp.sub_apply,PiLp.smul_apply,
      smul_eq_mul,AxisHeat.e,PiLp.single_apply,ite_true,mul_one]
    rw [add_sub_right_comm]
    exact congrArg (fun v => v / p.a) (a _ (down_mem j) (x - (δ b y).2 0))
  rw [lifted_off f (mt e.mp j),lifted_off f j]

theorem flow_period (a : periodic p f) (j : ℕ) : periodic p (flow p f j) := by
  intro t _ x
  simp only [flow,wave,piece,avg,lifted_period a]

theorem GlobalF.duhamel (a : GlobalF p f M) (d : 0 ≤ M) (q : periodic p f) :
    Forward p (Terminal.duhamel p f) := by
  obtain ⟨N,m,w⟩ := a.forward d
  exact ⟨a.classical d,flow_period q 0,w.cont m (a.classical d) .v⟩

theorem duhamel_even (a : GlobalF p f M) (d : 0 ≤ M) (q : periodic p f)
    (l : evenOn p f) : evenOn p (duhamel p f .v) := by
  apply (a.duhamel d q).evenOn (by simp [duhamel,flow_init])
  have b := duhamel_solves (a.lift d).data
  intro u j
  rw [b (flip_mem.mpr j),b j]; exact l _ j

end Ricci5.Kummer.Terminal
