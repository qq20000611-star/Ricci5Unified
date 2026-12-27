import Ricci5.KummerA4Mirrored
import Ricci5.KummerA5ClassicalHeat

/-! # Classical solutions with the prescribed traces and both weighted readings -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def BothF (p : Params) (b : Pattern) (f : Fn) (q L : ℝ) :=
  ∀ c, b.atEvent c → LocalF p c f q L
def BothU (p : Params) (b : Pattern) (U : Jet) (q L : ℝ) :=
  ∀ c, b.atEvent c → LocalU p c U q L

structure Datum (p : Params) (b : Pattern) (f : Fn) : Prop where
  circ : periodic p f
  sym : b.Sym p f
  global : ∃ G, 0 ≤ G ∧ GlobalF p f G
  localF : ∃ L, 0 ≤ L ∧ BothF p b f p.γ L

structure Regular (p : Params) (b : Pattern) (U : Jet) (q : ℝ) : Prop where
  forward : Forward p U
  sym : b.Sym p (U .v)
  global : ∃ G, 0 ≤ G ∧ GlobalU p U G
  localU : ∃ L, 0 ≤ L ∧ BothU p b U q L

structure Solves (p : Params) (b : Pattern) (f : Fn) (U : Jet) : Prop where
  regular : Regular p b U p.w
  initial : Initial p b U
  pde : EqOn (heat p U) f p.strip

variable {p : Params} {b : Pattern} {c q M L : ℝ} {f : Fn} {V : Chain} {U : Jet}

theorem BothF.mono (a : BothF p b f q M) (h : M ≤ L) : BothF p b f q L :=
  fun _ e _ d => (a _ e d).mono d.pos h
theorem BothU.mono (a : BothU p b U q M) (h : M ≤ L) : BothU p b U q L :=
  fun _ e _ d => (a _ e d).mono d.pos h

theorem collect_both (h : ∀ c, b.atEvent c → ∃ L, 0 ≤ L ∧ LocalU p c U q L) :
    ∃ L, 0 ≤ L ∧ BothU p b U q L := by
  obtain ⟨A,d,a⟩ := h _ b.atCenter
  obtain ⟨B,e,g⟩ := h _ b.atNegative
  refine ⟨A+B,by positivity,?_⟩
  rintro c (rfl|rfl) u y
  · exact (a y).mono y.pos (le_add_of_nonneg_right e)
  exact (g y).mono y.pos (le_add_of_nonneg_left d)

theorem Datum.strong (a : Datum p b f) (e : b.atEvent c) :
    ∃ M, Strong p c f M ∧ Input₁ p c p.base f M := by
  obtain ⟨G,d,g⟩ := a.global
  obtain ⟨L,m,l⟩ := a.localF
  obtain ⟨A,i,z⟩ := (l c e).boxes g d m
  obtain ⟨N,y⟩ := z.weak i.le g d
  have t := y.nn
  exact ⟨A+N,⟨by positivity,(g.lift d).data,fun _ r =>
    (z r).mono r (le_add_of_nonneg_right t)⟩,y.mono (le_add_of_nonneg_left i.le)⟩

theorem Datum.local_solution (a : Datum p b f) (e : b.atEvent c)
    (v : SmoothHeat p V) (t : Cancels p c f V) :
    ∃ L, 0 ≤ L ∧ LocalU p c (tuned p f V) p.w L := by
  obtain ⟨M,h,j⟩ := a.strong e
  obtain ⟨A,d,u⟩ := v.box_bound c p.base (p.k+2)
  obtain ⟨C,w,g⟩ := terminal_estimate p c
  have m := h.nn
  have l : M ≤ M+A := le_add_of_nonneg_right d.le
  have y : Strong p c f (M+A) := ⟨m.trans l,h.data,fun _ r => (h.boxes r).mono r l⟩
  exact ⟨C*(M+A),by positivity,g y ⟨j.mono l,v.toCaloric,t,
    fun i _ n => (u i n).mono (le_add_of_nonneg_left m)⟩⟩

theorem Datum.cancels (a : Datum p b f) (e : b.atEvent c) :
    Cancels p c f (homogeneous p b f) := by
  obtain ⟨M,_,h⟩ := a.strong e
  exact mirror_cancel h.temp a.sym e

theorem Datum.solves (a : Datum p b f) : Solves p b f (adjusted p b f) := by
  obtain ⟨G,d,g⟩ := a.global
  refine ⟨⟨(g.duhamel d a.circ).add (fourier_forward _ _ _),?_,?_,?_⟩,adjusted_initial _ _ _,
    heat_tuned (g.lift d).data _⟩
  · intro w u m
    have x := duhamel_even g d a.circ (a.sym w) u m
    have y := fourier_sym p b (adjustment p b f) w u m
    exact congrArg₂ (·+·) x y
  · obtain ⟨A,i,x⟩ := g.forward d
    obtain ⟨B,j,y⟩ := fourier_global p b (adjustment p b f)
    exact ⟨A+B,by positivity,Full.add x y⟩
  exact collect_both fun _ e => a.local_solution e (fourier_smooth _ _ _) (a.cancels e)

end Ricci5.Kummer.Terminal
