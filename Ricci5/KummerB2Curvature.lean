import Ricci5.KummerB2Second

/-! # Curvature data of a normal chart -/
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

namespace Normal
variable (n : Normal g x)
include n

theorem curvature (i j k l) :
    RM g x i j k l =
      D (fun y => Γ g y i l j) k x - D (fun y => Γ g y i k j) l x := by
  simp [RM,riemann,n.zero]

theorem lowered_eq (i j k l) : lowered g x i j k l = RM g x i j k l := by
  simp [lowered,n.orth,Matrix.one_apply,RM]

theorem first_bianchi (i j k l) :
    RM g x i j k l + RM g x i k l j + RM g x i l j k = 0 := by
  have d a b c : D (fun y => Γ g y i a b) c x = D (fun y => Γ g y i b a) c x :=
    partial_germ_eq (n.reg.near.mono fun _ r => fibre_symbol_symm r i a b) c
  rw [n.curvature,n.curvature,n.curvature,d l j,d k j,d k l]
  ring

theorem flatRicci (h : RF g x) : FlatRicci (RM g x) := by
  have s i j k l : RM g x i j k l = -RM g x j i k l := by
    rw [← n.lowered_eq,← n.lowered_eq,lowered_skew_first n.reg]
  have t i j k l : RM g x i j k l = -RM g x i j l k := by
    rw [← n.lowered_eq,← n.lowered_eq,lowered_skew_last n.reg]
  refine ⟨?_,fun i j => s j i,h⟩
  -- The four permutations used in KummerOrbitModeCurvature.curvature_symmetry.
  intro i j k l
  have a := n.first_bianchi j i k l
  have d := n.first_bianchi k l i j
  have e := n.first_bianchi l k i j
  rw [s j i,t j k l,s j l] at a
  rw [s k i,t i k j,s k j,t j k l] at d
  rw [s l k,s l i,t l j k] at e
  linarith only [a,d,e,n.first_bianchi i j k l]

theorem gamma_sum {v : IX → X → ℝ} (d : ∀ l, DifferentiableAt ℝ (v l) x) (i j k) :
    D (fun y => ∑ p, Γ g y p j k * v p y) i x =
      ∑ p, D (fun y => Γ g y p j k) i x * v p x := by
  have a p := gamma_diff n.reg p j k
  rw [partial_sum (F:=fun p y => Γ g y p j k * v p y) (fun p => (a p).fun_mul (d p))]
  simp only [partial_mul_at (a _) (d _),n.zero,zero_mul,add_zero]

theorem second_eq (a : MatC 2 T x) (i j k l) :
    second g T x i j k l = D (D (fun y => T y k l) j) i x -
      (∑ p, D (fun y => Γ g y p j k) i x * T x p l) -
      ∑ p, D (fun y => Γ g y p j l) i x * T x k p := by
  have u p q := (a p q).differentiableAt (by norm_num)
  have s := jet_diff (a k l) j
  have b := DifferentiableAt.fun_sum (u:=Finset.univ) fun p _ =>
    (gamma_diff n.reg p j k).fun_mul (u p l)
  have c := DifferentiableAt.fun_sum (u:=Finset.univ) fun p _ =>
    (gamma_diff n.reg p j l).fun_mul (u k p)
  unfold second nablaTensor
  rw [partial_sub (s.fun_sub b) c,partial_sub s b,
    n.gamma_sum (v:=fun p y => T y p l) (fun p => u p l),
    n.gamma_sum (v:=fun p y => T y k p) (fun p => u k p)]

theorem commute (a : MatC 2 T x) : covariant (RM g x) (T x) (second g T x) := by
  intro i j k l
  rw [n.second_eq a,n.second_eq a,partials_commute (a k l) i j]
  simp only [n.curvature,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring
end Normal

end Local
end Ricci5.Kummer.AxialGauge
