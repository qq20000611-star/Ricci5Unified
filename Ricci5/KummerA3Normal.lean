import Ricci5.KummerA3Taylor
import Ricci5.CapFiniteComparison

/-! # The jet of a Laplace type operator in geodesic coordinates and radial gauge -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open scoped RealInnerProductSpace
namespace Core
variable {N : Type*}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev Four := Fin 4 → ℝ
def unit (i : Fin 4) : Four := Pi.single i 1

/-- In a fixed Euclidean realization of the bundle, W holds the value,
    first derivatives, spatial second derivatives and possibly redundant
    frame components. The four derivative directions need only be chosen
    pointwise. No global tangent framing is necessary. -/
structure Atlas (N W E : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  c : ℝ
  positive : 0 < c
  u : W →L[ℝ] E
  dt : W →L[ℝ] E
  dz : W →L[ℝ] E
  dzz : W →L[ℝ] E
  X : N → Four → N
  zero : ∀ x, X x 0 = x
  frame : N → Four → E →L[ℝ] E
  id : ∀ x v, frame x 0 v = v
  short : ∀ x, ∀ᶠ h in 𝓝 0, ∀ v, ‖frame x h v‖ ≤ ‖v‖
  D : N → Four → W →L[ℝ] Four →L[ℝ] E
  DD : N → W →L[ℝ] Four →L[ℝ] Four →L[ℝ] E
  V : N → E →L[ℝ] E
  B : ℝ
  nonneg : 0 ≤ B
  potential : ∀ x, ‖V x‖ ≤ B

namespace Atlas
variable (b : Atlas N W E)

def val (f : N → W) (x : N) (y : Four) : E := b.frame x y (b.u (f (b.X x y)))
def grad (f : N → W) (x : N) (y : Four) := b.D x y (f (b.X x y))

structure Regular (f : N → W) : Prop where
  first : ∀ x, ∀ᶠ y in 𝓝 0, HasFDerivAt (b.val f x) (b.grad f x y) y
  second : ∀ x, HasFDerivAt (b.grad f x) (b.DD x (f x)) 0

structure Taylor (f : ℕ → N → W) : Prop where
  first : ∀ x, ∀ᶠ y in 𝓝 0, Remainder (fun n => b.val (f n) x)
    (fun n => b.grad (f n) x y) univ y
  second : ∀ x, Remainder (fun n => b.grad (f n) x)
    (fun n => b.DD x (f n x)) univ 0

variable {b}

theorem Taylor.regular {φ : ℕ → ℕ} {f : ℕ → N → W} {g : N → W}
    (h : b.Taylor f) (hm : StrictMono φ)
    (lim : ∀ x, Tendsto (fun n => f (φ n) x) atTop (𝓝 (g x))) : b.Regular g := by
  have l (x y) : Tendsto (fun n => b.grad (f (φ n)) x y) atTop (𝓝 (b.grad g x y)) :=
    ((b.D x y).continuous.tendsto _).comp (lim _)
  constructor
  · intro x
    filter_upwards [h.first x] with y hy
    exact hy.full hm (fun z => ((b.frame x z).continuous.tendsto _).comp
      ((b.u.continuous.tendsto _).comp (lim _))) (l x y)
  · exact fun x => (h.second x).full hm (l x) (((b.DD x).continuous.tendsto _).comp (lim _))

variable (b)

def lap (x : N) (v : W) : E :=
  ∑ i, b.DD x v (unit i) (unit i)

def heat (x : N) (v : W) : E :=
  b.dt v - b.c • b.dzz v - (b.lap x v + b.V x (b.u v))

theorem continuous_heat (x : N) : Continuous (b.heat x) := by
  unfold heat lap
  fun_prop

end Atlas
end Core
end Ricci5.Kummer.MovingCap
