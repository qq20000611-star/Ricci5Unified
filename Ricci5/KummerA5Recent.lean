import Ricci5.KummerA5CoarseBound

/-! # Heat at lags below the cutoff and its first spatial derivative for L¹ data -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def recent (p : Params) (f : Fn) (n j : ℕ) (u : Point) :=
  ∑' i, wave p f (scale (level p n) i) j u

variable {p : Params} {c ε M : ℝ} {f : Fn} {V : Chain} {j n : ℕ} {u : Point}

theorem small_order (q : j ≤ 1) : 0 < 2 - (j:ℝ) := by
  linarith [show (j:ℝ) ≤ 1 by exact_mod_cast q]

namespace Input₁
variable (a : Input₁ p c ε f M) (l : level p n ≤ ε)
include a l

theorem recent_rate (q : j ≤ 1) (h : Box p c (level p n) u) (i : ℕ) :
    |wave p f (scale (level p n) i) j u| ≤ expense p c ε*M*(level p n)^p.γ *
      (scale (level p n) i)^((2:ℝ)-j) :=
  a.wave_bound ⟨scale_pos (level_pos _ _) i,scale_le (level_pos _ _) i,
    level_le _ _,h,Or.inl l⟩ (by omega)

theorem recent_sum (q : j ≤ 1) (h : Box p c (level p n) u) :
    Summable (fun i => wave p f (scale (level p n) i) j u) ∧
    |recent p f n j u| ≤ expense p c ε*geom (2-j)*M*level p n ^ exponent p j := by
  have h₀ := level_pos p n
  have m := a.nn
  have d := expense_pos p c ε
  obtain ⟨x,v⟩ := geo_paid h₀ (small_order q) (by positivity) (a.recent_rate l q h)
  refine ⟨x,v.trans_eq ?_⟩
  rw [show exponent p j = p.γ + (2-(j:ℝ)) by unfold exponent Params.γ; ring,
    Real.rpow_add h₀]
  ring

theorem flow_sum (q : j ≤ 1) (h : Box p c (level p n) u) :
    Summable (fun i => wave p f (scale p.base i) j u) := by
  apply (summable_nat_add_iff n).mp
  simpa only [Nat.add_comm _ n,scale_add p.base n,level] using! (a.recent_sum l q h).1

theorem cut (q : j ≤ 1) (h : Box p c (level p n) u) :
    flow p f j u = pastSum p f n j u + recent p f n j u :=
  flow_split p f (a.flow_sum l q h) n

theorem space (h : Box p c (level p n) u) (x : |u.2-c| < level p n) :
    HasDerivAt (fun y => flow p f 0 (u.1,y)) (flow p f 1 u) u.2 := by
  let S := Ioo (c-level p n) (c+level p n)
  have j : u.2 ∈ S := by rcases abs_lt.mp x with ⟨x,y⟩; exact ⟨by linarith,by linarith⟩
  have g (y) (d : y ∈ S) : Box p c (level p n) (u.1,y) :=
    ⟨h.mem,abs_le.mpr ⟨by linarith [d.1],by linarith [d.2]⟩,h.past⟩
  have e : HasDerivAt (fun y => recent p f n 0 (u.1,y)) (recent p f n 1 u) u.2 := by
    apply hasDerivAt_tsum_of_isPreconnected
      (g:=fun i y => wave p f (scale (level p n) i) 0 (u.1,y))
      (g':=fun i y => wave p f (scale (level p n) i) 1 (u.1,y))
      ((geo_summable (level_pos p n) (small_order (le_refl 1))).mul_left
        (expense p c ε*M*(level p n)^p.γ))
      isOpen_Ioo isPreconnected_Ioo
      (fun i v _ => a.temp.wave_space (scale_pos (level_pos _ _) i) 0 _ v) _
      j (a.recent_sum l (by decide : 0 ≤ 1) h).1 j
    intro i v b; rw [Real.norm_eq_abs]; exact a.recent_rate l le_rfl (g v b) i
  rw [a.cut l le_rfl h]
  exact ((a.temp.past_space n 0 u.1 u.2).add e).congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioo.mem_nhds j] with y d; exact a.cut l (by decide) (g y d))
end Input₁

end Ricci5.Kummer.Terminal
