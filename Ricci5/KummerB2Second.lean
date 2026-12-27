import Ricci5.KummerB2ConnectionVariation
import Ricci5.KummerScalarVariation

/-! # Actual covariant Hessians in a normal frame -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Local
open Schauder.SecondOrder.Change
open OrthogonalSlice (fibreRicci lieMetric)
local notation "Γ" => christoffel
variable {g h T : X → Mx} {x q : X} {F : X → X}

open Ricci5.PeriodMoments.PeriodForm

def RM (g : X → Mx) (x : X) : Curv :=
  fun i j k l => riemann g x i j k l

/-- At a normal origin the outer covariant derivative is an ordinary partial. -/
def second (g T : X → Mx) (x : X) : Curv :=
  fun i j k l => D (fun y => nablaTensor g T y j k l) i x

theorem Normal.dg (n : Normal g x) (i j k) :
    D (fun y => g y j k) i x = 0 := by
  simp only [metric_derivative n.reg,← lower_gamma n.reg.at_point,n.zero,mul_zero,
    Finset.sum_const_zero,add_zero]

theorem Normal.contract (n : Normal g x) {w : IX → X → ℝ}
    (d : ∀ j, DifferentiableAt ℝ (w j) x) (i p) :
    D (fun y => ∑ l, g y p l * w l y) i x = D (w p) i x := by
  have s l := (n.reg.smooth p l).differentiableAt (by norm_num)
  rw [partial_sum (F:=fun l y => g y p l * w l y) (fun l => (s l).mul (d l))]
  simp only [partial_mul_at (s _) (d _),n.dg,zero_mul,zero_add]
  simp [n.orth,Matrix.one_apply]

theorem nabla_diff (r : RegularAt g x) (a : MatC 2 T x) (i j k) :
    DifferentiableAt ℝ (fun y => nablaTensor g T y i j k) x :=
  ((jet_diff (a j k) i).sub (DifferentiableAt.fun_sum fun l _ =>
    (gamma_diff r l i j).mul ((a l k).differentiableAt (by norm_num)))).sub
      (DifferentiableAt.fun_sum fun l _ =>
        (gamma_diff r l i k).mul ((a j l).differentiableAt (by norm_num)))

theorem cycle_d (r : RegularAt g x) (a : MatC 2 T x) (k p i j) :
    D (cycle g T p i j) k x = dGamma (second g T x) k i j p := by
  have s := nabla_diff r a
  unfold cycle
  rw [partial_sub ((s _ _ _).fun_add (s _ _ _)) (s _ _ _),partial_add (s _ _ _) (s _ _ _)]
  rfl

variable {f : Family}
namespace Vary
variable (v : Vary g T f x)
include v

theorem tensor₂ : MatC 2 T x := fun i j => (v.tensor i j).of_le (by simp)

variable [FlatShape]

theorem mixed (n : Normal g x) (k p i j) :
    2 * dot (space (gamma f p i j) k) 0 x = dGamma (second g T x) k i j p := by
  have d l := (v.christoffel_smooth l i j).temporal.fixed.differentiableAt (by simp)
  have e : (fun y => ∑ l, g y p l * (2 * dot (gamma f l i j) 0 y))
      =ᶠ[𝓝 x] cycle g T p i j := v.near.mono fun _ b => b.lower p i j
  have m := partial_germ_eq e k
  rw [n.contract (w:=fun l y => 2 * dot (gamma f l i j) 0 y)
      (fun l => (d l).const_mul 2),LocalMetric.partial_scale,
    cycle_d v.reg v.tensor₂] at m
  rw [(v.christoffel_smooth _ _ _).commute]
  exact m
end Vary

end Local
end Ricci5.Kummer.AxialGauge
