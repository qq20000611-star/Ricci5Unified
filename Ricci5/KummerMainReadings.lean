import Ricci5.KummerMainComparison

/-! # Global and two-event estimates with one explicit budget -/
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

/-- These readings do not prescribe the values off the strip. -/
structure Readings (p : Params) (b : Pattern) (q : ℝ) (U : Jet) (M : ℝ) : Prop where
  nn : 0 ≤ M
  deriv : Terminal.Classical p U
  circ : periodic p (U .v)
  sym : b.Sym p (U .v)
  global : GlobalU p U M
  near : BothU p b U q M

namespace Readings

theorem mono (h : Readings p b q U M) (k : M ≤ N) : Readings p b q U N :=
  ⟨h.nn.trans k,h.deriv,h.circ,h.sym,Full.mono h.global zero_lt_one k,h.near.mono k⟩

theorem regular (h : Readings p b q U M) : Regular p b U q :=
  ⟨⟨h.deriv,h.circ,h.global.cont h.nn h.deriv _⟩,h.sym,⟨M,h.nn,h.global⟩,M,h.nn,h.near⟩

theorem some (h : Regular p b U q) : ∃ M : ℝ, 0 < M ∧ Readings p b q U M := by
  obtain ⟨a,i,g⟩ := h.global
  obtain ⟨b',j,l⟩ := h.localU
  exact ⟨a+b'+1,by positivity,by positivity,h.forward.deriv,h.forward.circ,h.sym,
    Full.mono g zero_lt_one (by linarith),l.mono (by linarith)⟩

theorem clip (h : Readings p b q U M) : Readings p b q (Terminal.clip p U) M :=
  ⟨h.nn,h.regular.extend.forward.deriv,h.regular.extend.forward.circ,h.regular.extend.sym,
   Full.congr h.global (clip_eq _ _),h.near.congr (clip_eq _ _)⟩

theorem zero (p : Params) (b : Pattern) (q : ℝ) : Readings p b q 0 0 :=
  ⟨le_rfl,Terminal.Classical.zero _,fun _ _ _ => rfl,fun _ _ _ => rfl,
    Full.zero _ _ _ _,fun _ _ _ _ => Full.zero _ _ _ _⟩

theorem lower (h : Readings p b q U M) (d : r ≤ q) : Readings p b r U M :=
  ⟨h.nn,h.deriv,h.circ,h.sym,h.global,fun c a _ x =>
    (h.near c a x).lower x.pos x.dup h.nn d⟩

theorem add (h : Readings p b q U M) (d : Readings p b q V N) :
    Readings p b q (U+V) (M+N) :=
  ⟨add_nonneg h.nn d.nn,h.deriv.add d.deriv,h.circ.add d.circ,h.sym.add d.sym,
    Full.add h.global d.global,h.near.add d.near⟩

theorem mul (h : Readings p b q U M) (a : ℝ) : Readings p b q (a • U) (|a| * M) :=
  ⟨mul_nonneg (abs_nonneg _) h.nn,h.deriv.smul _,h.circ.smul _,h.sym.smul _,
    Full.smul h.global _,h.near.smul _⟩

theorem of_X (w : X p b) : Readings p b p.k w.raw ‖w‖ :=
  lower (q:=p.w) ⟨norm_nonneg _,w.deriv,w.circ,w.sym,w.global,w.near⟩ p.k_lt.le

theorem limit {ι : Type*} {L : Filter ι} [L.NeBot] {W : ι → Jet}
    (t : Tendsto W L (𝓝 U)) (h : ∀ᶠ n in L, Readings p b q (W n) M) :
    Readings p b q U M := by
  obtain ⟨_,i⟩ := h.exists
  refine ⟨i.nn,Limits.classical_limit t i.nn (h.mono fun _ d => ⟨d.global,d.deriv⟩),
    ?_,?_,Limits.full t (h.mono fun _ d => d.global),
    fun c a _ x => Limits.full t (h.mono fun _ d => d.near c a x)⟩
  · intro v hv x
    exact tendsto_nhds_unique_of_eventuallyEq (Limits.point t _ (v,x+2*Real.pi))
      (Limits.point t _ (v,x)) (h.mono fun _ b => b.circ v hv x)
  intro e u hu
  exact tendsto_nhds_unique_of_eventuallyEq (Limits.point t _ (flip u)) (Limits.point t _ u)
    (h.mono fun _ b => b.sym e u hu)

end Readings

end Drift

end Ricci5.Kummer.Main
