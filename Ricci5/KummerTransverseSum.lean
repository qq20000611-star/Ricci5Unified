import Ricci5.KummerTransverseFamily

/-! # Closure of uniform transverse estimates under local equality and finite sums -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Transverse

open Kummer.AxisHeat Parametrix AtlasHeat SliceHeat MeasureTheory
open ProductAtlas (Mild)
variable {T α M N C r : ℝ} {z y : Y} {D U : Set Y}
  {ι X : Type} [TopologicalSpace X] {L : Prefixes ι T} {f g : X → ι → Field}
  {x : X} {K S : Set X}

namespace Germ

theorem zero (L : Prefixes ι T) (α : ℝ) (x : X) (z : Y) :
    Germ L α (fun _ _ => 0) x z := by
  obtain ⟨_,m,_,p,b⟩ := Uniform.zero L α z
  exact ⟨_,univ_mem,_,m,_,p,fun _ _ => b⟩

theorem value (h : Germ L α f x z) : Uniform L α (f x) z := by
  obtain ⟨_,k,_,v,_,n,b⟩ := h
  exact ⟨_,v,_,n,b _ (mem_of_mem_nhds k)⟩

theorem congr (h : Germ L α f x z) (s : S ∈ 𝓝 x) (d : U ∈ 𝓝[slab T] z)
    (e : ∀ p ∈ S, ∀ a, ∀ y ∈ U, f p a y = g p a y) : Germ L α g x z := by
  obtain ⟨_,k,_,v,_,n,b⟩ := h
  refine ⟨_,inter_mem k s,_,inter_mem v d,_,n,fun p m a => ⟨?_,?_⟩⟩
  · intro y j
    rw [← e p m.2 a y j.1.2]
    exact (b p m.1 a).1 _ ⟨j.1.1,j.2⟩
  intro y i w l r hr o
  rw [← e p m.2 a _ i.1.2,← e p m.2 a _ l.1.2]
  exact (b p m.1 a).2 ⟨i.1.1,i.2⟩ ⟨l.1.1,l.2⟩ hr o

theorem add (h : Germ L α f x z) (l : Germ L α g x z) :
    Germ L α (fun p a y => f p a y + g p a y) x z := by
  obtain ⟨_,k,D,v,_,n,b⟩ := h
  obtain ⟨_,r,U,u,_,m,c⟩ := l
  refine ⟨_,inter_mem k r,_,inter_mem v u,_,add_nonneg n m,fun p i a => ?_⟩
  have q := b.mono Subset.rfl (inter_subset_left (t:=U)) le_rfl p i.1 a
  have j := c.mono Subset.rfl (inter_subset_right (s:=D)) le_rfl p i.2 a
  rw [add_mul]
  exact ⟨q.1.add j.1,q.2.add j.2⟩

theorem sum {J : Type} [Fintype J] {f : J → X → ι → Field} (v : ∀ j, Germ L α (f j) x z) :
    Germ L α (fun p a y => ∑ j, f j p a y) x z := by
  classical
  suffices ∀ s : Finset J, Germ L α (fun p a y => ∑ j ∈ s, f j p a y) x z from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using! (zero L α x z)
  | insert i s p ih =>
    simp only [Finset.sum_insert p]
    exact (v i).add ih

end Germ

end Ricci5.Transverse
