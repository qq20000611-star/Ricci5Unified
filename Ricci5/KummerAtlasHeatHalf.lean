import Ricci5.KummerAtlasHeatSolution

/-! # Time Hölder estimates with parabolic order above one -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

def Half (T α : ℝ) (F : Field) (z : Y) : Prop :=
  ∃ D ∈ 𝓝[slab T] z, ∃ M : ℝ, 0 ≤ M ∧ Bdd D F M ∧ Tick D F (1+α) M

namespace Half

theorem const (c : ℝ) : Half T α (fun _ => c) z :=
  ⟨univ,univ_mem,|c|,abs_nonneg _,fun _ _ => le_rfl,fun _ _ _ _ _ _ _ _ => by
    rw [sub_self,abs_zero]; positivity⟩

variable (a : Half T α F z) (b : Half T α G z)
include a

theorem congr (h : F =ᶠ[𝓝[slab T] z] G) : Half T α G z := by
  obtain ⟨D,d,M,p,u,v⟩ := a
  refine ⟨_,inter_mem d (show {x | F x = G x} ∈ _ from h),M,p,?_,?_⟩
  · exact fun y l => by rw [←show F y = G y from l.2]; exact u _ l.1
  intro x j y l r e n s
  rw [←show F y = G y from l.2,←show F x = G x from j.2]
  exact v j.1 l.1 e n s

omit a in
theorem comp {g : E → E} (a : Half T α F (change g z))
    (h : ContinuousAt g z.2) : Half T α (fun y => F (change g y)) z := by
  obtain ⟨S,l,M,p,v,o⟩ := a
  have c : ContinuousAt (change g) z :=
    continuousAt_fst.prodMk_nhds (h.comp continuousAt_snd)
  have e : ∀ᶠ y in 𝓝[slab T] z, change g y ∈ S :=
    c.continuousWithinAt.tendsto_nhdsWithin (fun _ w => w) l
  refine ⟨_,e,M,p,fun _ y => v _ y,?_⟩
  intro x m y n r w a s
  have u : (change g y).2 = (change g x).2 := congrArg g s
  exact o m n w ⟨by rw [u,sub_self,norm_zero]; exact w.le,a.time⟩ u

include b

theorem add : Half T α (fun y => F y+G y) z := by
  obtain ⟨D,d,M,p,u,v⟩ := a
  obtain ⟨S,k,N,q,i,j⟩ := b
  exact ⟨_,inter_mem d k,_,add_nonneg p q,(u.restrict inter_subset_left).add
    (i.restrict inter_subset_right),(v.restrict inter_subset_left).add (j.restrict inter_subset_right)⟩

theorem mul : Half T α (fun y => F y*G y) z := by
  obtain ⟨D,d,M,p,u,v⟩ := a
  obtain ⟨S,k,N,q,i,j⟩ := b
  refine ⟨_,inter_mem d k,2*M*N,by positivity,?_,?_⟩
  · intro x a
    rw [abs_mul]
    exact mul_le_mul ((u _ a.1).trans (by linarith)) (i _ a.2) (abs_nonneg _) (by positivity)
  intro x a y b r h l s
  have A := mul_le_mul (u y b.1) (j a.2 b.2 h l s) (abs_nonneg _) p
  have B := mul_le_mul (v a.1 b.1 h l s) (i x a.2) (abs_nonneg _) (by positivity)
  rw [←abs_mul] at A B
  apply (abs_sub_le _ (F y*G x) _).trans
  rw [←mul_sub,←sub_mul]
  exact (add_le_add A B).trans_eq (by ring)

end Half

end Ricci5.AtlasHeat
