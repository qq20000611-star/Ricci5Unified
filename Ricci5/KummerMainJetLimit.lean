import Ricci5.KummerMainDerivativeLimit

/-! # Closed Hölder inequalities and compatibility of the full limiting jet -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion


namespace Limits
variable {ι : Type*} {L : Filter ι} [L.NeBot] {α q r M : ℝ} {D : Set Point}
  {f : ι → Fn} {F : Fn} {V : ι → Jet} {U : Jet} {p : Params}

theorem bdd (t : Tendsto f L (𝓝 F)) (h : ∀ᶠ n in L, Bdd D (f n) M) : Bdd D F M :=
  fun x k => le_of_tendsto (tendsto_pi_nhds.mp t x).abs (h.mono fun _ b => b x k)

theorem osc (t : Tendsto f L (𝓝 F)) (h : ∀ᶠ n in L, Osc D (f n) α M) : Osc D F α M :=
  fun x k y j _ d e => le_of_tendsto
    (((tendsto_pi_nhds.mp t y).sub (tendsto_pi_nhds.mp t x)).abs)
    (h.mono fun _ b => b k j d e)

theorem tick (t : Tendsto f L (𝓝 F)) (h : ∀ᶠ n in L, Tick D (f n) α M) : Tick D F α M :=
  fun x k y j _ d e a => le_of_tendsto
    (((tendsto_pi_nhds.mp t y).sub (tendsto_pi_nhds.mp t x)).abs)
    (h.mono fun _ b => b k j d e a)

theorem full (t : Tendsto V L (𝓝 U)) (h : ∀ᶠ n in L, Full D (V n) α q r M) :
    Full D U α q r M :=
  ⟨fun i => bdd (tendsto_pi_nhds.mp t i) (h.mono fun _ b => b.sup i),
    osc (tendsto_pi_nhds.mp t _) (h.mono fun _ b => b.hess),
    osc (tendsto_pi_nhds.mp t _) (h.mono fun _ b => b.rate),
    tick (tendsto_pi_nhds.mp t _) (h.mono fun _ b => b.tick)⟩

omit [L.NeBot] in
theorem point (t : Tendsto V L (𝓝 U)) (i : Slot) (u : Point) :
    Tendsto (fun n => V n i u) L (𝓝 (U i u)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t i) u

theorem spatial {i j : Slot} (t : Tendsto V L (𝓝 U))
    (d : ∀ᶠ n in L, ∀ v ∈ p.I, ∀ x, HasDerivAt (fun y => V n i (v,y)) (V n j (v,x)) x)
    (a : ∀ᶠ n in L, Osc p.strip (V n j) p.α M)
    (v : ℝ) (hv : v ∈ p.I) (x : ℝ) :
    HasDerivAt (fun y => U i (v,y)) (U j (v,x)) x := by
  rw [← hasDerivWithinAt_univ]
  let z := fun y : ℝ => (v,y)
  refine derivative (f:=fun n y => V n i (z y)) (g:=fun n y => V n j (z y))
    convex_univ (mem_univ _) (fun y _ => point t i (z y)) (point t j (z x))
    (d.mono fun _ hn y _ => (hn v hv y).hasDerivWithinAt) ?_
  exact oscillation (q:=z) (mem_univ _) (by unfold z; fun_prop) (fun _ _ => hv) a

theorem classical_limit (t : Tendsto V L (𝓝 U)) (m : 0 ≤ M)
    (h : ∀ᶠ n in L, GlobalU p (V n) M ∧ Terminal.Classical p (V n)) :
    Terminal.Classical p U := by
  constructor
  · apply spatial (M:=2*M) t (h.mono fun _ b => b.2.space)
    filter_upwards [h] with n b
    simpa only [Real.one_rpow,mul_one] using
      (Full.first b.1 zero_lt_one m (rect_strip p) b.2).osc
  · exact spatial t (h.mono fun _ b => b.2.second) (h.mono fun _ b => b.1.hess)
  intro x v hv
  let z := fun y : ℝ => (y,x)
  refine derivative (f:=fun n y => V n .v (z y)) (g:=fun n y => V n .t (z y))
    (convex_Icc _ _) hv (fun y _ => point t .v (z y)) (point t .t (z v))
    (h.mono fun _ hn => hn.2.time x) ?_
  exact oscillation (q:=z) hv (by unfold z; fun_prop) (fun _ h => h)
    (h.mono fun _ b => b.1.rate)

end Limits

end Ricci5.Kummer.Main
