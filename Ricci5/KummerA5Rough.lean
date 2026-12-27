import Ricci5.KummerA5Budget

/-! # Pointwise Taylor remainders for the true Duhamel integral and its finite adjustment -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {u : Point} {c ε M r : ℝ} {V : Chain} {f : Fn}

/-- The derivative is taken on an open interval in the lifted spatial coordinate.
The time interval is closed, including the terminal event. -/
structure TwoOrders (p : Params) (c r : ℝ) (V : Chain) (N : ℝ) : Prop where
  value : ∀ j ≤ 1, Bdd (patch p c r) (V j) (N * r^(p.w-(j:ℝ)))
  deriv : ∀ u ∈ patch p c r, |u.2-c| < r →
    HasDerivAt (fun x => V 0 (u.1,x)) (V 1 u) u.2

structure IntegralIdentity (p : Params) (c r : ℝ) (f : Fn) : Prop where
  abs : ∀ u ∈ patch p c r, IntegrableOn (convolution p f u) (Ioc 0 (u.1-p.t₀))
  eq : EqOn (flow p f 0) (integralHeat p f) (patch p c r)
  deriv : ∀ u ∈ patch p c r, |u.2-c| < r →
    HasDerivAt (fun x => integralHeat p f (u.1,x)) (flow p f 1 u) u.2

theorem Input₁.identity (a : Input₁ p c ε f M)
    (d : 0 < r) (l : r ≤ p.base) (h : 2*r ≤ ε) : IntegralIdentity p c r f := by
  obtain ⟨i,w,s⟩ := choose_level d l
  have z (u : Point) (q : Box p c r u) := a.integral_eq (s.le.trans h) (q.inc w)
  refine ⟨fun u q => (z u q).1,fun {u} q => (z u q).2,?_⟩
  intro u q x
  apply (a.first d l h q x).congr_of_eventuallyEq
  have n : Continuous (fun y : ℝ => |y-c|) := by fun_prop
  filter_upwards [n.continuousAt.eventually (gt_mem_nhds x)] with y k
  exact (z (u.1,y) ⟨q.mem,k.le,q.past⟩).2.symm

theorem two_orders (p : Params) (c ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f V M}, Matched p c ε f V M →
      ∀ {r}, 0 < r → r ≤ p.base → 2*r ≤ ε → TwoOrders p c r (flow p f + V) (C*M) := by
  obtain ⟨A,d,h⟩ := point_order p c ε (j:=0) (by decide)
  obtain ⟨B,e,g⟩ := point_order p c ε (j:=1) le_rfl
  refine ⟨A+B,by positivity,?_⟩
  intro f V M a r i l s
  have m := a.input.nn
  refine ⟨?_,fun _ q v => a.first i l s q v⟩
  intro j k
  interval_cases j
  · exact (h a i l s).mono (by unfold exponent; gcongr; linarith)
  exact (g a i l s).mono (by unfold exponent; gcongr; linarith)

theorem weak_both (p : Params) (b : Pattern) (ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f M}, Input₁ p b.center ε f M →
      ∀ {r}, 0 < r → r ≤ p.base → 2*r ≤ ε →
        IntegralIdentity p b.center r f ∧
        TwoOrders p b.center r (flow p f - expansion p b.center (moments p b.center f)) (C*M) ∧
        TwoOrders p b.center r (flow p f + homogeneous p b f) (C*M) := by
  obtain ⟨A,d,h⟩ := expansion_cost p b.center ε
  obtain ⟨B,e,g⟩ := tuning_cost p b ε
  obtain ⟨L,w,k⟩ := two_orders p b.center ε
  have d' := zero_lt_one.trans_le d
  have e' := zero_lt_one.trans_le e
  refine ⟨L*(A+B),by positivity,?_⟩
  intro f M a r i l s
  have m := a.nn
  refine ⟨a.identity i l s,?_,?_⟩
  · have y := k (h a) i l s
    simp only [expansion,map_neg,←sub_eq_add_neg] at y
    exact ⟨fun j z => (y.value j z).mono (by rw [mul_assoc L (A+B) M]; gcongr; linarith),y.deriv⟩
  have y := k (g a) i l s
  exact ⟨fun j z => (y.value j z).mono (by rw [mul_assoc L (A+B) M]; gcongr; linarith),y.deriv⟩

end Ricci5.Kummer.Terminal
