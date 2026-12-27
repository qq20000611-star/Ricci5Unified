import Ricci5.KummerMainSpeed

/-! # The physical forcing space with a common global and local bound -/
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

variable {f g : Fn}

structure ForcingBound (p : Params) (b : Pattern) (f : Fn) (M : ℝ) : Prop where
  nn : 0 ≤ M
  circ : periodic p f
  sym : b.Sym p f
  global : GlobalF p f M
  near : BothF p b f p.γ M

namespace ForcingBound

theorem datum (h : ForcingBound p b f M) : Datum p b f :=
  ⟨h.circ,h.sym,⟨M,h.nn,h.global⟩,M,h.nn,h.near⟩

theorem of_Y (v : Y p b) : ForcingBound p b v.src ‖v‖ :=
  ⟨norm_nonneg _,v.circ,v.sym,v.global,v.near⟩

theorem zero (p : Params) (b : Pattern) : ForcingBound p b 0 0 :=
  ⟨le_rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,Source.zero _ _ _ _,fun _ _ _ _ => Source.zero _ _ _ _⟩

theorem mono (h : ForcingBound p b f M) (g : M ≤ N) : ForcingBound p b f N :=
  ⟨h.nn.trans g,h.circ,h.sym,Source.mono h.global zero_lt_one g,h.near.mono g⟩

theorem add (h : ForcingBound p b f M) (k : ForcingBound p b g N) : ForcingBound p b (f+g) (M+N) :=
  ⟨add_nonneg h.nn k.nn,h.circ.add k.circ,h.sym.add k.sym,Source.add h.global k.global,
    fun c i _ u => (h.near c i u).add (k.near c i u)⟩

theorem mul (h : ForcingBound p b f M) (x : ℝ) : ForcingBound p b (x • f) (|x| * M) :=
  ⟨mul_nonneg (abs_nonneg _) h.nn,h.circ.smul _,h.sym.smul _,Source.smul h.global _,
    fun c i _ u => (h.near c i u).smul x⟩

theorem norm (h : ForcingBound p b f M) : ‖h.datum.pack‖ ≤ 2*M := by
  rw [two_mul]
  exact h.datum.norm_le h.global h.nn h.near h.nn

end ForcingBound

theorem parity (a : Speed p g M) (h : Readings p b q U N) :
    periodic p (g * U .z) ∧ b.Sym p (g * U .z) := by
  constructor
  · intro t h₁ x
    simp only [Pi.mul_apply,a.circ t h₁ x,h.deriv.period h.circ .z t h₁ x]
  intro k y i
  rw [Pi.mul_apply,Pi.mul_apply,a.odd _ i,h.deriv.parity (h.sym k) _ i]
  simp [sign]

theorem n_weight (p : Params) : p.γ ≤ p.n := by
  linarith [weight_diff p,p.gain.lt]

theorem advect (a : Speed p g M) (h : Readings p b p.k U N) :
    ForcingBound p b (g * U .z) (8*M*N) := by
  have m := a.nn
  have n := h.nn
  obtain ⟨i,j⟩ := parity a h
  have k : 2*(2*M)*(2*N) = 8*M*N := by ring
  refine ⟨by positivity,i,j,?_,?_⟩
  · have v := Full.first h.global zero_lt_one n (rect_strip p) h.deriv
    exact ((Source.mul a.global v zero_lt_one (by positivity) (by positivity)).unit 0).mono
      zero_lt_one k.le
  intro c e u x
  have t := (h.near c e x).first x.pos n (rect_cyl p _ _) h.deriv
  have v := (a.local_cost x).mul t x.pos (by positivity) (by positivity)
  rw [k,zero_add,Params.k,Nat.cast_succ,add_sub_cancel_right] at v
  exact v.lower x.pos x.dup (by positivity) (n_weight p)

end Drift

end Ricci5.Kummer.Main
