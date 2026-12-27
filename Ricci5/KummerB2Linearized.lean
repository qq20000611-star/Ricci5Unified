import Ricci5.KummerB2Second

/-! # Differentiating the Ricci-flat equation -/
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

variable {f : Family}
namespace Vary
variable (v : Vary g T f x)
include v

theorem nabla_symm (a b c) :
    nablaTensor g T x a b c = nablaTensor g T x a c b := by
  have u : (fun y => T y b c) =ᶠ[𝓝 x] fun y => T y c b :=
    v.near.mono fun _ k => congrFun (congrFun k.symm c) b
  have e i j : T x i j = T x j i := congrFun (congrFun v.symm j) i
  have s l : Γ g x l a b * T x l c = Γ g x l a b * T x c l := by rw [e l c]
  have t l : Γ g x l a c * T x b l = Γ g x l a c * T x l b := by rw [e b l]
  simp only [nablaTensor,partial_germ_eq u,s,t]
  ring

theorem hess_symm (a b) : (second g T x a b)ᵀ = second g T x a b := by
  ext i j
  exact partial_germ_eq (f:=fun y => nablaTensor g T y b j i)
    (h:=fun y => nablaTensor g T y b i j) (v.near.mono fun _ k => k.nabla_symm b j i) a

theorem dGamma_symm (a b c d) :
    dGamma (second g T x) a b c d = dGamma (second g T x) a c b d := by
  have h : second g T x a d b c = second g T x a d c b :=
    congrFun (congrFun (v.hess_symm a d) c) b
  unfold dGamma
  rw [h,add_comm]

variable [FlatShape]

theorem riemann_d (n : Normal g x) (l k i j) :
    HasDerivAt (fun t => riemann (f t) x l k i j)
      ((dGamma (second g T x) i k j l - dGamma (second g T x) j k i l)/2) 0 := by
  have a := v.christoffel_smooth
  have p (u w b c e r) : HasDerivAt
      (fun t => Γ (f t) x u w b * Γ (f t) x c e r) 0 0 := by
    have d := (a u w b).has.mul (a c e r).has
    have z i j k : gamma f i j k 0 x = 0 := by rw [gamma,v.base,n.zero]
    simp only [z,mul_zero,zero_mul,zero_add] at d
    exact d
  have d := (((a l j k).spatial i).has.sub ((a l i k).spatial j).has).add
    (HasDerivAt.fun_sum (u:=Finset.univ) fun m _ =>
      (p m j k l i m).sub (p m i k l j m))
  have e : (dGamma (second g T x) i k j l - dGamma (second g T x) j k i l)/2 =
      dot (space (gamma f l j k) i) 0 x - dot (space (gamma f l i k) j) 0 x := by
    rw [v.dGamma_symm i k j,v.dGamma_symm j k i,← v.mixed n,← v.mixed n]
    ring
  rw [e]
  simp only [sub_zero,Finset.sum_const_zero,add_zero] at d
  exact d

theorem linearized (n : Normal g x) : twiceRicci (second g T x) = 0 := by
  ext i j
  have d := HasDerivAt.fun_sum (u:=Finset.univ) fun k _ => v.riemann_d n k i k j
  have e : (fun t : ℝ => (0:ℝ)) =ᶠ[𝓝 0] fun t => fibreRicci (f t) x i j :=
    (TX_time v.flat).mono fun _ k => (k i j).symm
  have h := (d.congr_of_eventuallyEq e).unique (hasDerivAt_const (0:ℝ) 0)
  rw [← Finset.sum_div,div_eq_zero_iff] at h
  exact h.resolve_right (by norm_num)
end Vary

end Local
end Ricci5.Kummer.AxialGauge
