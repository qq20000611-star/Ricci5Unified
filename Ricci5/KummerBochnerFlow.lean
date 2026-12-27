import Ricci5.KummerBochnerProduct

/-! # Bochner identity for a moving frame at the level of diffusion jets -/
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

def driftD (B : Square) (p : Row) (i : Ix) := ∑ j, B i j * p j

structure HeatRow (g : Ix → Ix → Jet a) (w : Row) (B : Square) (u : Ix → Jet a) : Prop where
  closed : Symm (derivs u)
  equation : ∀ i, act w (u i) = driftD B (vals u) i + price g (derivs u) i

/-- Lowering the two indices of the inverse metric Koszul expression.
For constant covectors this is the negative Christoffel symbol. -/
def Lowered (g : Ix → Ix → Jet a) (C : Row → Square) :=
  ∀ p, raise a (C p) = christ g p

def hess (C : Row → Square) (u : Ix → Jet a) := derivs u + C (vals u)

def Evolve (g : Ix → Ix → Jet a) (w : Row) (B : Square) (C : Row → Square) :=
  ∀ p r, form (fun i j => act w (g i j)) p r =
    -(form a (driftD B p) r + form a (driftD B r) p) - 2 * inner a (C p) (C r)

theorem HeatRow.leg_eq (r : MetricJet g) (c : Lowered g C₀)
    (f : HeatRow g w B₀ u) (p : Row) :
    leg g w u p = form a (driftD B₀ (vals u)) p - 2 * inner a (derivs u) (C₀ p) := by
  rw [inner,c,square_trace g f.closed,←slot_trace r.sym,←price_trace]
  simp only [leg,f.equation,form,derivs,mul_add,add_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

theorem bochner (r : MetricJet g) (c : Lowered g C₀) (e : Evolve g w B₀ C₀)
    (f : HeatRow g w B₀ u) (h : HeatRow g w B₀ v) :
    act w (form g u v) = -(2 * inner a (hess C₀ u) (hess C₀ v)) := by
  rw [act_form r,e,f.leg_eq r c,h.leg_eq r c,hess,hess,inner_add,
      inner_comm r.sym (derivs u) (_ + _),inner_add,inner_comm r.sym (C₀ (vals u)) (_ + _),
      inner_add,inner_comm r.sym (derivs v) (derivs u),inner_comm r.sym (C₀ (vals v)) (derivs u),
      inner_comm r.sym (C₀ (vals v)) (C₀ (vals u))]
  ring

end Ricci5.Bochner
