import Ricci5.KummerBochnerDual

/-! # Bochner evolution expressed in heat-coordinate jets alone -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bochner

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {a : Square} {U₁ U₂ : Ix → Jet a} {g : Ix → Ix → Jet a} {w : Row}

open Jet
variable {u v : Ix → Jet a} {B₀ : Square} {C₀ : Row → Square}

variable {r : Ix → Ix → Jet a}

def jac (r : Ix → Ix → Jet a) (i : Ix) := vals (r i)

def gram (g r : Ix → Ix → Jet a) (i j : Ix) := form g (r i) (r j)

def changeD (g r : Ix → Ix → Jet a) (i j k : Ix) :=
  tangent a (jac r i) (gram g r j k)

def koszul (D : Ix → Square) (i j k : Ix) :=
  (D k i j + D j i k - D i j k) / 2

def forcing (a : Square) (D : Ix → Square) (i j : Ix) :=
  -(2 * inner (dual a) (koszul D i) (koszul D j))

theorem hess_sym (h : MetricJet g) (e : HeatRow g w B₀ u) : Symm (hess (lower g) u) :=
  fun i j => by simp only [hess,Pi.add_apply,e.closed i j,lower_symm h _ i j]

theorem koszul_image (h : MetricJet g) (d : invertible a)
    (e : ∀ i, HeatRow g w B₀ (r i)) (i : Ix) :
    koszul (changeD g r) i = raise (grads a (jac r)) (hess (lower g) (r i)) := by
  funext j k
  have c := lowered g d
  simp only [koszul,changeD,gram,jac,tangent_cov h c,raise,grads]
  rw [swap (hess_sym h (e i)) (gradient a (vals (r k))) (gradient a (vals (r j))),
    swap (hess_sym h (e j)) (gradient a (vals (r k))) (gradient a (vals (r i))),
    swap (hess_sym h (e k)) (gradient a (vals (r j))) (gradient a (vals (r i)))]
  ring

theorem gram_val (h : MetricJet g) (r : Ix → Ix → Jet a) (i j : Ix) :
    (gram g r i j).v = raise (jac r) a i j := by
  rw [gram,form_v]
  simp only [h.values]
  rfl

theorem image_equation (h : MetricJet g) (d : invertible a) (b : invertible (jac r))
    (f : Evolve g w B₀ (lower g)) (e : ∀ i, HeatRow g w B₀ (r i)) (i j : Ix) :
    act w (gram g r i j) = forcing (raise (jac r) a) (changeD g r) i j := by
  rw [gram,bochner h (lowered g d) f (e i) (e j),forcing,koszul_image h d e,
    koszul_image h d e,inner_frame,grad_basis h.sym d b]

end Ricci5.Bochner
