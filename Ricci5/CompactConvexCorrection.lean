import Ricci5.CompactBarycentricMap
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! Schauder's compact-convex argument in the locally convex topology of
local jets. Only finite-dimensional Brouwer is used in the approximation. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Coupling
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [LocallyConvexSpace ℝ E]

theorem compact_convex_from_ball {K : Set E} (kc : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty)
    (F : K → K) (cf : Continuous F)
    (balls : ∀ S : Finset K, ∀ f : closedBall (0:EuclideanSpace ℝ S) 1 →
      closedBall (0:EuclideanSpace ℝ S) 1, Continuous f → ∃ y, f y=y) :
    ∃ x : K, F x=x := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp kc
  obtain ⟨p₀,hp₀⟩ := ne
  let d (x : K) := (F x:E)-(x:E)
  have cd : Continuous d := (continuous_subtype_val.comp cf).sub continuous_subtype_val
  have closed : IsClosed (range d) := (isCompact_range cd).isClosed
  by_contra no
  have away : (0:E)∉range d := by
    rintro ⟨x,hx⟩
    exact no ⟨x,Subtype.ext (sub_eq_zero.mp hx)⟩
  obtain ⟨V,⟨zero,op,conv⟩,avoid⟩ := (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.mp
    (closed.isOpen_compl.mem_nhds away)
  let U (v : K) := {x : K | (F x:E)-(v:E)∈V}
  have ou (v : K) : IsOpen (U v) := op.preimage ((continuous_subtype_val.comp cf).sub continuous_const)
  have cover : (univ:Set K)⊆⋃ v, U v := by
    intro x hx
    exact mem_iUnion.mpr ⟨F x,by simpa [U] using zero⟩
  obtain ⟨S,coverS⟩ := isCompact_univ.elim_finite_subcover U ou cover
  have cover' : (univ:Set K)⊆⋃ i : S, U i.val := by
    intro x hx
    obtain ⟨i,mem,hi⟩ := mem_iUnion₂.mp (coverS hx)
    exact mem_iUnion.mpr ⟨⟨i,mem⟩,hi⟩
  obtain ⟨ρ,sub⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ
    (fun i : S => U i.val) (fun i => ou i.val) (locallyFinite_of_finite _) cover'
  have sum (x : K) : ∑ i : S, ρ i x=1 := by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  obtain ⟨x,center⟩ := finite_barycentric_fixed cv (⟨p₀,hp₀⟩:K) (fun i : S => i.val)
    (fun i x => ρ i x) (fun i => (ρ i).continuous) (fun i x => ρ.nonneg i x) sum (balls S)
  let v (i : S) := if ρ i x=0 then 0 else (F x:E)-(i.val:E)
  have inside (i : S) : v i∈V := by
    by_cases hi : ρ i x=0
    · simpa [v,hi] using zero
    · simpa [v,hi,U] using sub i (subset_closure (show x∈Function.support (ρ i) from hi))
  have member := conv.sum_mem (t:=Finset.univ) (w:=fun i : S => ρ i x)
    (fun i _ => ρ.nonneg i x) (sum x) (fun i _ => inside i)
  have val : (∑ i : S, ρ i x • v i)=d x := by
    calc
      _ = ∑ i : S, ρ i x • ((F x:E)-(i.val:E)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : ρ i x=0 <;> simp [v,h]
      _ = _ := by simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,sum,one_smul,←center,d]
  exact (avoid (val ▸ member)) ⟨x,rfl⟩

end Ricci5.Coupling
