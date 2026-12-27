import Ricci5.KummerSliceHeatAlgebra
import Ricci5.KummerProductAtlasMild

/-! # Prefix estimates with a shared neighborhood for nearby transverse parameters -/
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

def Bounds (L : Prefixes ι T) (α : ℝ) (f : X → ι → Field) (K : Set X) (D : Set Y) (M : ℝ) :=
  ∀ x ∈ K, ∀ a, Bdd (D ∩ slab (L.time a)) (f x a) (M*L.size a) ∧
    Osc (D ∩ slab (L.time a)) (f x a) α (M*L.size a)

def Region (L : Prefixes ι T) (α : ℝ) (f : X → ι → Field) (K : Set X) (z : Y) :=
  ∃ D ∈ 𝓝[slab T] z, ∃ M : ℝ, 0 ≤ M ∧ Bounds L α f K D M

def Germ (L : Prefixes ι T) (α : ℝ) (f : X → ι → Field) (x : X) (z : Y) :=
  ∃ K ∈ 𝓝 x, Region L α f K z

omit [TopologicalSpace X] in
theorem Bounds.mono (b : Bounds L α f K D M) (e : S ⊆ K) (d : U ⊆ D) (k : M ≤ N) :
    Bounds L α f S U N := by
  intro x m a
  have p := mul_le_mul_of_nonneg_right k (L.nn a)
  have s : U ∩ slab (L.time a) ⊆ D ∩ slab (L.time a) := inter_subset_inter_left _ d
  exact ⟨((b x (e m) a).1.restrict s).mono p,((b x (e m) a).2.restrict s).mono p⟩

theorem region (k : IsCompact K) (h : ∀ x ∈ K, Germ L α f x z) : Region L α f K z := by
  apply k.induction_on (p:=fun D => Region L α f D z)
  · exact ⟨_,univ_mem,0,le_rfl,fun _ h => h.elim⟩
  · rintro _ _ s ⟨_,d,_,p,b⟩
    exact ⟨_,d,_,p,b.mono s Subset.rfl le_rfl⟩
  · rintro _ _ ⟨_,d,_,p,b⟩ ⟨_,e,_,q,c⟩
    refine ⟨_,inter_mem d e,_,add_nonneg p q,fun x m => ?_⟩
    exact m.elim (b.mono Subset.rfl inter_subset_left (le_add_of_nonneg_right q) x)
      (c.mono Subset.rfl inter_subset_right (le_add_of_nonneg_left p) x)
  · intro x e
    obtain ⟨_,d,b⟩ := h x e
    exact ⟨_,mem_nhdsWithin_of_mem_nhds d,b⟩

end Ricci5.Transverse
