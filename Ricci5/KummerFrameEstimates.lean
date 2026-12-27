import Ricci5.KummerFrameSymbols
import Ricci5.KummerFrameRegular

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The transformed coefficients have uniform Hölder bounds depending
only on the original bounds and the constant frame. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.Schauder.SecondOrder.Frame
open LocalMetric LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {C : Square} {x : E} {g : MetricField} {v : E → E}
variable {S : Set E} {s t α K M : ℝ}
variable {o : E} {O : Set E} {U J L : ℝ}

theorem box_congr {f w : E → ℝ} (h : Box S t α f M) (he : ∀ x∈S, w x=f x) :
    Box S t α w M := by
  refine ⟨h.nonneg,fun x hx => ?_,fun x hx y hy => ?_⟩
  · rw [he x hx]
    exact h.sup _ hx
  · rw [he x hx,he y hy]
    exact h.osc _ hx _ hy

def coeffCost (K L : ℝ) :=
  max (cost K (cost K L)) (max (cost K (cost K (cost K L))) (cost K (cost K (cost K (cost K L)))))

theorem coefficients (hC : IsUnit C.det) (fit : ‖act C‖*t≤s) (ht : 0<t) (ha : 0≤α)
    (hc : ∀ a i, |C a i|≤K) (hi : ∀ a i, |C⁻¹ a i|≤K)
    (h : RoughChart g v 1 O (act C o) s α U J L) :
    ConnectionBounds (metric C g) 1 (closedBall o t) t α (coeffCost K L) := by
  have hs := h.field.radius
  constructor
  · intro i j
    have b (a d : I) : Box (closedBall o t) t α
        (fun y => (g (act C y))⁻¹ a d) L := by
      simpa only [one_mul] using! pull_box (act C) hs ht fit ha (h.connection.inverse a d)
    have z := two_box (A:=fun y => ((g (act C y))⁻¹ : Square)) (C:=(C⁻¹)ᵀ)
      ht.le (fun a k => hi k a) b i j
    refine (box_congr z ?_).mono (le_max_left _ _)
    intro y _
    rw [one_mul,inverse_entry]
  · intro l i j
    have b (a q d : I) : Box (closedBall o t) t α
        (fun y => Γ g (act C y) a q d) L :=
      pull_box (act C) hs ht fit ha (h.connection.gamma a q d)
    have z := linear_box ht.le (hi l) (fun a =>
      two_box (A:=fun y => Γ g (act C y) a) ht.le hc (b a) i j)
    refine (box_congr z ?_).mono ((le_max_left _ _).trans (le_max_right _ _))
    intro y hy
    exact symbols hC (h.regular _ (pull_sub _ fit hy)) l i j
  · intro l i j k
    have b (a u q d : I) : Box (closedBall o t) t α
        (fun y => D (fun z => Γ g z a q d) u (act C y)) L :=
      pull_box (act C) hs ht fit ha (h.connection.derivative a q d u)
    have z := linear_box ht.le (hi l) (fun a =>
      three_box (A:=fun y u q d => D (fun z => Γ g z a q d) u (act C y)) ht.le hc (b a) k i j)
    refine (box_congr z ?_).mono ((le_max_right _ _).trans (le_max_right _ _))
    intro y hy
    exact symbol_derivative hC (h.regular _ (pull_sub _ fit hy)) l i j k

theorem transformed (hC : IsUnit C.det) (fit : ‖act C‖*t≤s) (ht : 0<t) (ha : 0≤α)
    (hc : ∀ a i, |C a i|≤K) (hi : ∀ a i, |C⁻¹ a i|≤K)
    (h : RoughChart g v 1 O (act C o) s α U J L) :
    RoughChart (metric C g) (form C v) 1 ((act C) ⁻¹' O) o t α
      (cost K U) (cost K J) (coeffCost K L) :=
  ⟨field fit ht hc h.field, fun _ hx => regular hC (h.regular _ (pull_sub _ fit hx)),
    coefficients hC fit ht ha hc hi h,forcing hC fit ht ha hc h⟩

end Ricci5.Kummer.Schauder.SecondOrder.Frame
