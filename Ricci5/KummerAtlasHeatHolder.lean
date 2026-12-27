import Ricci5.KummerAtlasHeatSpace

/-! # A local algebra of parabolic Hölder germs on the closed slab -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

def Local (T α : ℝ) (F : Field) (z : Y) : Prop :=
  ∃ D ∈ 𝓝[slab T] z, ∃ M : ℝ, 0 ≤ M ∧ Bdd D F M ∧ Osc D F α M

namespace Local

theorem of_bounds (u : Bdd D F M) (v : Osc D F α N) (d : D ∈ 𝓝[slab T] z) :
    Local T α F z :=
  ⟨_,d,max 0 (max M N),le_max_left _ _,
   u.mono ((le_max_left _ _).trans (le_max_right _ _)),
   v.mono ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem const (c : ℝ) : Local T α (fun _ => c) z :=
  ⟨univ,univ_mem,|c|,abs_nonneg _,fun _ _ => le_rfl,fun _ _ _ _ _ _ _ => by
    rw [sub_self,abs_zero]; positivity⟩

variable (a : Local T α F z) (b : Local T α G z)
include a

theorem congr (h : F =ᶠ[𝓝[slab T] z] G) : Local T α G z := by
  obtain ⟨D,d,M,p,u,v⟩ := a
  refine ⟨_,inter_mem d (show {x | F x = G x} ∈ _ from h),M,p,?_,?_⟩
  · exact fun y l => by rw [←show F y = G y from l.2]; exact u _ l.1
  intro x j y l r e n
  rw [←show F y = G y from l.2,←show F x = G x from j.2]
  exact v j.1 l.1 e n

theorem cont (k : Fraction α) : ContinuousWithinAt F (slab T) z := by
  obtain ⟨D,d,M,p,u,v⟩ := a
  by_cases h : z ∈ slab T
  · exact (v.cont k.pos z (mem_of_mem_nhdsWithin h d)).mono_of_mem_nhdsWithin d
  have c : IsClosed (slab T) := isClosed_Icc.preimage continuous_fst
  rw [ContinuousWithinAt,notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [c.closure_eq])]
  exact tendsto_bot

include b

theorem add : Local T α (fun y => F y+G y) z := by
  obtain ⟨D,d,M,p,u,v⟩ := a
  obtain ⟨S,k,N,q,i,j⟩ := b
  exact ⟨_,inter_mem d k,_,add_nonneg p q,(u.restrict inter_subset_left).add
    (i.restrict inter_subset_right),(v.restrict inter_subset_left).add (j.restrict inter_subset_right)⟩

theorem sub : Local T α (fun y => F y-G y) z := by
  obtain ⟨D,d,M,p,u,v⟩ := a
  obtain ⟨S,k,N,q,i,j⟩ := b
  exact ⟨_,inter_mem d k,_,add_nonneg p q,(u.restrict inter_subset_left).sub
    (i.restrict inter_subset_right),(v.restrict inter_subset_left).sub (j.restrict inter_subset_right)⟩

theorem mul : Local T α (fun y => F y*G y) z := by
  obtain ⟨D,d,M,p,u,v⟩ := a
  obtain ⟨S,k,N,q,i,j⟩ := b
  refine ⟨_,inter_mem d k,2*M*N,by positivity,?_,?_⟩
  · intro x a
    rw [abs_mul]
    exact mul_le_mul ((u _ a.1).trans (by linarith)) (i _ a.2) (abs_nonneg _) (by positivity)
  intro x a y b r h l
  have A := mul_le_mul (u y b.1) (j a.2 b.2 h l) (abs_nonneg _) p
  have B := mul_le_mul (v a.1 b.1 h l) (i x a.2) (abs_nonneg _) (by positivity)
  rw [←abs_mul] at A B
  apply (abs_sub_le _ (F y*G x) _).trans
  rw [←mul_sub,←sub_mul]
  exact (add_le_add A B).trans_eq (by ring)

end Local

end Ricci5.AtlasHeat
