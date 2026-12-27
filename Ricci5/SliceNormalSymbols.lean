import Ricci5.SliceStrain

/-! Local coordinates with the actual shift removed at fixed time.
All derivatives are those of the original metric and lapse. The
vanishing mixed block is a condition on a neighborhood. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.OrthogonalSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {N : CoordinateSpace (d+1) → ℝ} {x : CoordinateSpace (d+1)}

structure Block (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)) (N : CoordinateSpace (d+1) → ℝ) (x : CoordinateSpace (d+1)) : Prop where
  regular : RegularAt g x
  positive : 0<N x
  smooth : ContDiffAt ℝ 2 N x
  normal : ∀ᶠ y in 𝓝 x, g y 0 0=N y*N y
  cross : ∀ᶠ y in 𝓝 x, ∀ i : Fin d, g y 0 i.succ=0

def strain (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)) (x : CoordinateSpace (d+1)) : CoordinateMatrix d :=
  fun i j => D (fun y => g y i.succ j.succ) 0 x

def raised (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)) (x : CoordinateSpace (d+1)) := (tangents (g x))⁻¹ * strain g x

namespace Block
variable (h : Block g N x)
include h

theorem near : ∀ᶠ y in 𝓝 x, Block g N y := by
  filter_upwards [h.regular.near,h.smooth.continuousAt.eventually (lt_mem_nhds h.positive),
    h.smooth.eventually (by norm_num),eventually_eventually_nhds.mpr h.normal,
    eventually_eventually_nhds.mpr h.cross] with y a b c e f
  exact ⟨a,b,c,e,f⟩

theorem reverse (i : Fin d) : g x i.succ 0=0 :=
  (real_metric_symm h.regular.at_point _ _).trans (h.cross.self_of_nhds i)

theorem cross_d (i : Fin d) (k : Fin (d+1)) :
    D (fun y => g y 0 i.succ) k x=0 := by
  rw [partial_germ_eq (f:=fun y => g y 0 i.succ) (h:=fun _ => 0)
    (h.cross.mono fun _ e => e i),partialDeriv_const]

theorem reverse_d (i : Fin d) (k : Fin (d+1)) :
    D (fun y => g y i.succ 0) k x=0 := by
  rw [partial_germ_eq (f:=fun y => g y i.succ 0) (h:=fun _ => 0)
    (h.near.mono fun _ e => e.reverse i),partialDeriv_const]

theorem normal_d (k : Fin (d+1)) :
    D (fun y => g y 0 0) k x=2*N x*D N k x := by
  have b := h.smooth.differentiableAt (by norm_num)
  rw [partial_germ_eq (f:=fun y => g y 0 0) (h:=fun y => N y*N y) h.normal,
    partial_mul_at b b]
  ring

theorem strain_symm (i j : Fin d) : strain g x i j=strain g x j i :=
  partial_germ_eq (h.regular.positive.mono fun _ e => real_metric_symm e i.succ j.succ) 0

theorem normal_lower (i j : Fin (d+1)) :
    N x*N x*Γ g x 0 i j=firstKind g x 0 i j := by
  have e := lower_gamma (g:=g) (x:=x) h.regular.at_point 0 i j
  rw [Fin.sum_univ_succ,h.normal.self_of_nhds] at e
  simpa only [h.cross.self_of_nhds,zero_mul,Finset.sum_const_zero,add_zero] using! e

theorem normal_tan (i j : Fin d) :
    N x*N x*Γ g x 0 i.succ j.succ= -strain g x i j/2 := by
  rw [h.normal_lower,firstKind,h.reverse_d,h.reverse_d,strain]
  ring

theorem normal_mixed (i : Fin (d+1)) : N x*Γ g x 0 0 i=D N i x := by
  have e := h.normal_lower 0 i
  rw [firstKind,h.normal_d,partial_germ_eq
    (f:=fun y => g y i 0) (h:=fun y => g y 0 i)
    (h.regular.positive.mono fun _ a => real_metric_symm a i 0)] at e
  apply mul_left_cancel₀ h.positive.ne'
  linear_combination e

theorem symm (a i j : Fin (d+1)) : Γ g x a i j=Γ g x a j i := by
  have e : (fun k => Γ g x k i j)=(fun k => Γ g x k j i) := by
    rw [gamma_vec,gamma_vec]
    exact congrArg _ (funext fun k => firstKind_symmetric h.regular k i j)
  exact congrFun e a

end Block

end Ricci5.LocalMetric.OrthogonalSlice
