import Ricci5.KummerA5Unique

/-! # Reflection of the classical heat operator and parity of every differentiated slot -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def sign : Slot → ℝ
  | .z => -1
  | _ => 1

def reflect (U : Jet) : Jet := fun i u => sign i * U i (flip u)

variable {p : Params} {U : Jet} {u : Point} {f : Fn}

@[simp] theorem flip_mem : flip u ∈ p.strip ↔ u ∈ p.strip := Iff.rfl

theorem Classical.reflect (h : Classical p U) : Classical p (Terminal.reflect U) := by
  constructor
  · intro t j x
    have a := (h.space _ j (-x)).comp x (hasDerivAt_id' x).neg
    simpa [Terminal.reflect,flip,sign,Function.comp_def] using! a
  · intro t j x
    have a := ((h.second _ j (-x)).comp x (hasDerivAt_id' x).neg).neg
    simpa [Terminal.reflect,flip,sign,Function.comp_def] using! a
  intro x t j
  simpa [Terminal.reflect,flip,sign] using! h.time (-x) t j

theorem heat_reflect (p : Params) (U : Jet) (u : Point) :
    heat p (reflect U) u = heat p U (flip u) := by simp [heat,reflect,sign]

theorem Classical.parity (h : Classical p U) (d : evenOn p (U .v)) (i : Slot) (j : u ∈ p.strip) :
    U i (flip u) = sign i * U i u := by
  have a : EqOn (Terminal.reflect U .v) (U .v) p.strip := fun y l => by
    simp only [Terminal.reflect,sign,one_mul,d _ l]
  have x := h.reflect.equal h a i j
  cases i <;> simp only [Terminal.reflect,sign,neg_one_mul,one_mul] at * <;> linarith

theorem periodic.reflect (a : periodic p f) : periodic p (fun u => f (flip u)) := by
  intro t h x
  simpa only [flip,neg_add,Function.Periodic] using! (a t h).neg (-x)

theorem Forward.reflect (h : Forward p U) : Forward p (Terminal.reflect U) := by
  have c : Continuous flip := continuous_fst.prodMk continuous_snd.neg
  have e : Terminal.reflect U .v = U .v ∘ flip := by funext u; simp [Terminal.reflect,sign]
  constructor
  · exact h.deriv.reflect
  · rw [e]; exact h.circ.reflect
  rw [e]
  exact h.cont.comp c.continuousOn (show MapsTo flip p.strip p.strip from fun _ l => l)

theorem Forward.evenOn (h : Forward p U) (i : ∀ x, U .v (p.t₀,-x) = U .v (p.t₀,x))
    (e : Terminal.evenOn p (heat p U)) : Terminal.evenOn p (U .v) := by
  have a := h.reflect.unique h (fun x => by simp [Terminal.reflect,flip,sign,i])
    (fun u hu => by rw [heat_reflect]; exact e _ hu)
  intro u j; simpa only [Terminal.reflect,sign,one_mul] using a .v j

theorem Classical.period (h : Classical p U) (d : periodic p (U .v)) (i : Slot) :
    periodic p (U i) := by
  let V : Jet := fun l u => U l (u.1,u.2+2*Real.pi)
  have a : Classical p V := by
    constructor
    · intro t j x
      simpa only [V,Function.comp_def,mul_one] using!
        (h.space _ j (x+2*Real.pi)).comp x ((hasDerivAt_id' x).add_const (2*Real.pi))
    · intro t j x
      simpa only [V,Function.comp_def,mul_one] using!
        (h.second _ j (x+2*Real.pi)).comp x ((hasDerivAt_id' x).add_const (2*Real.pi))
    exact fun x _ j => h.time (x+2*Real.pi) _ j
  exact fun t j x => a.equal h (fun y l => d _ l y.2) i (show (t,x) ∈ p.strip from j)

end Ricci5.Kummer.Terminal
