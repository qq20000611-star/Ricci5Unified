import Ricci5.KummerCoveringChain
import Ricci5.KummerWeldBridge

/-! # Pulling a potential and perturbation to a model chart -/
set_option maxHeartbeats 90000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback up Shift Change Dual christ)
open Canvas (Room frame)
open ALE (Spin)
open Pencil (Sheet Stroke Input data)
open Weld (State)
variable {σ s r t α β : ℝ} {b v : Spin} {u w : Stroke}
    {F P : Spin × C2 → ℝ} {H K : Sheet C2}
    {x y : C2} {p q : Room} {h : Jet Room}
    {G N : State} {d e : Balance.Data Room ℝ} {c : Change Room}

open Kummer.AxisHeat ProductAtlas
open Canvas (sample decode)
open BaseMetric (height lateral)
open AtlasHeat Parametrix
variable {T : ℝ} {V W : J → Field} {a : E} {τ : Transition a} {ψ : C2 → C2}

def price (H : Sheet C2) (F : Spin × C2 → ℝ) (u : Stroke) (x : C2) (M : Form Room) :=
  cost (Weld.realize (H.input u x) (M,0,0)) (data F u x)

theorem cost_jet (Q : Input C2) (d : Balance.Data Room ℝ) (h : Jet Room) :
    cost (Weld.realize Q (h.val,0,0)) d = cost (Weld.realize Q h) d := by
  have i : Q.inv (h.val,0,0) = Q.inv h := rfl
  simp only [cost,State.speed,Weld.realize,i]

theorem price_jet (H : Sheet C2) (F : Spin × C2 → ℝ) (u : Stroke) (x : C2) (h : Jet Room) :
    price H F u x h.val = cost (Weld.realize (H.input u x) h) (data F u x) :=
  cost_jet _ _ h

theorem price_sample (H : Sheet C2) (F : Spin × C2 → ℝ) (u : Stroke)
    (V : J → Field) (z : Y) :
    price H F u (lateral z.2) (decode (live V z)) =
      cost (Weld.realize (H.input u (lateral z.2)) (sample V z)) (data F u (lateral z.2)) := by
  rw [←Canvas.sample_val]
  exact price_jet H F u _ _

theorem change_price (e₀ : Canvas.Bridge τ 1 ψ) (g : τ.Transports V W)
    (k : Mount.Fits H K ψ u.value (lateral a))
    (m : Canvas.Ready T H u V (t,a))
    (n : Canvas.Ready T K u W (t,τ.φ a))
    (b : ContDiffAt ℝ ∞ F (u.value,lateral a))
    (d : ContDiffAt ℝ ∞ P (u.value,ψ (lateral a)))
    (e : ∀ᶠ y in 𝓝 (u.value,lateral a), F y = P (y.1,ψ y.2)) :
    price H F u (lateral a) (decode (live V (t,a))) =
      price K P u (lateral (τ.φ a)) (decode (live W (t,τ.φ a))) := by
  have i := Weld.link (T:=T) (t:=t) e₀ g k (by rwa [Mount.turn_one]) n
  rw [Mount.turn_one] at i
  have j := follows (k.regular 1) e₀.jac b d e
  rw [e₀.lateral_eq] at j
  exact (price_sample H F u V (t,a)).trans
    ((transport i (healthy m.valid) (healthy n.valid) j).trans
      (price_sample K P u W (t,τ.φ a)).symm)

end Ricci5.Covering
