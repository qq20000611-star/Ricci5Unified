import Ricci5.KummerB2Deform

/-! # Linearizing the lowered connection before taking a spatial derivative -/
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

def cycle (g T : X → Mx) (p i j : IX) (x : X) :=
  nablaTensor g T x i j p + nablaTensor g T x j i p - nablaTensor g T x p i j

theorem cycle_eq (r : RegularAt g x) (s : (T x)ᵀ = T x) (p i j) :
    cycle g T p i j x =
      2 * (firstKind T x p i j - ∑ l, T x p l * Γ g x l i j) := by
  have u k l : T x k l = T x l k := congrFun (congrFun s l) k
  have h l : Γ g x l j i = Γ g x l i j := fibre_symbol_symm r l j i
  have a l : Γ g x l p i * T x l j = Γ g x l i p * T x j l := by
    rw [fibre_symbol_symm r l p i,u l j]
  have b l : Γ g x l p j = Γ g x l j p := fibre_symbol_symm r _ _ _
  simp only [cycle,nablaTensor,firstKind,h,a,b,u _ p,mul_comm (T x p _)]
  ring

variable {f : Family}
namespace Vary
variable (v : Vary g T f x)
include v

theorem first (p i j) : HasDerivAt (fun t => firstKind (f t) x p i j)
    (firstKind T x p i j) 0 := by
  have h a b c : HasDerivAt (fun t => D (fun y => f t y b c) a x)
      (D (fun y => T y b c) a x) 0 :=
    (v.smooth b c).has_space (v:=fun y => T y b c)
      (v.velocity.mono fun _ k => k b c) a
  exact (((h i j p).add (h j i p)).sub (h p i j)).const_mul _

variable [FlatShape]

theorem lower (p i j) :
    ∑ l, g x p l * (2 * dot (gamma f l i j) 0 x) = cycle g T p i j x := by
  have d := HasDerivAt.fun_sum (u:=Finset.univ) fun l _ =>
    (v.velocity.self_of_nhds p l).mul (v.christoffel_smooth l i j).has
  have e : (fun t => firstKind (f t) x p i j) =ᶠ[𝓝 0] fun t =>
      ∑ l, f t x p l * gamma f l i j t x :=
    (TX_time v.positive).mono fun _ a => (lower_gamma a p i j).symm
  have k := (d.congr_of_eventuallyEq e).unique (v.first p i j)
  simp only [Finset.sum_add_distrib,show ∀ l, gamma f l i j 0 x = Γ g x l i j from
    fun l => by rw [gamma,v.base],v.base] at k
  rw [cycle_eq v.reg v.symm,← k,add_sub_cancel_left,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
end Vary

end Local
end Ricci5.Kummer.AxialGauge
