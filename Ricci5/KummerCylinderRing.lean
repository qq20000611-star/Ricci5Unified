import Ricci5.KummerCylinderTransform

/-! # The local algebra of bounded families and its behavior under a coordinate change -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {J : Type*} {q : I → Coeff J} {u : J → I → Field}

variable {p : Ultrafilter I} {Q : Coeff J} {L : J → Field}

variable (P : BasisChange)

namespace Controlled

variable (a : Controlled l T α f z) (b : Controlled l T α g z)
include a b

theorem add : Controlled l T α (fun n y => f n y+g n y) z := by
  obtain ⟨D,d,M,m,u⟩ := a
  obtain ⟨S,s,N,v,w⟩ := b
  refine ⟨_,inter_mem d s,_,add_nonneg m v,?_⟩
  filter_upwards [u,w] with n i j
  exact ⟨(i.1.restrict inter_subset_left).add (j.1.restrict inter_subset_right),
    (i.2.restrict inter_subset_left).add (j.2.restrict inter_subset_right)⟩

theorem sub : Controlled l T α (fun n y => f n y-g n y) z := by
  obtain ⟨D,d,M,m,u⟩ := a
  obtain ⟨S,s,N,v,w⟩ := b
  refine ⟨_,inter_mem d s,_,add_nonneg m v,?_⟩
  filter_upwards [u,w] with n i j
  exact ⟨(i.1.restrict inter_subset_left).sub (j.1.restrict inter_subset_right),
    (i.2.restrict inter_subset_left).sub (j.2.restrict inter_subset_right)⟩

theorem mul : Controlled l T α (fun n y => f n y*g n y) z := by
  obtain ⟨D,d,M,m,u⟩ := a
  obtain ⟨S,s,N,v,w⟩ := b
  refine ⟨_,inter_mem d s,M*N+M*N,by positivity,?_⟩
  filter_upwards [u,w] with n i j
  have x := i.1.restrict (show D ∩ S ⊆ D from inter_subset_left)
  have y := j.1.restrict (show D ∩ S ⊆ S from inter_subset_right)
  exact ⟨(sup_mul m x y).mono (le_add_of_nonneg_right (by positivity)),
    osc_mul m v x y (i.2.restrict inter_subset_left) (j.2.restrict inter_subset_right)⟩

omit a b

theorem const (x : ℝ) : Controlled l T α (fun _ _ => x) z :=
  constant l (Local.const _)

theorem total [Fintype J] (h : ∀ j, Controlled l T α (u j) z) :
    Controlled l T α (fun n y => ∑ j, u j n y) z := by
  classical
  suffices ∀ s : Finset J, Controlled l T α (fun n y => ∑ j ∈ s, u j n y) z from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert i s h₀ ih => simp only [Finset.sum_insert h₀]; exact (h i).add ih

end Controlled

theorem osc_change (a : Osc D F α M) :
    Osc (change P ⁻¹' D) (F ∘ change P) α (M * stretch P^α) := by
  intro x m y n r t u
  exact (a m n (mul_pos (positive P) t) (linear_near P u)).trans_eq (by
    rw [Real.mul_rpow (positive P).le t.le,mul_assoc])

end Ricci5.Cylinder
