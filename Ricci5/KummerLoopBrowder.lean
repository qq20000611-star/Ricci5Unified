import Ricci5.KummerCompactFixedPoint

/-! # A fixed point for a correspondence with open inverse images -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Loop

open Coupling
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [T2Space X] {K : Set X}

theorem diagonal (kc : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty)
    (U : K → Set K) (o : ∀ y, IsOpen (U y))
    (covers : ∀ x, ∃ y, x ∈ U y)
    (closed : ∀ x, Convex ℝ (Subtype.val '' {y : K | x ∈ U y})) :
    ∃ x : K, x ∈ U x := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp kc
  have cover : (univ : Set K) ⊆ ⋃ y, U y := fun x _ => mem_iUnion.mpr (covers x)
  obtain ⟨S,c⟩ := isCompact_univ.elim_finite_subcover U o cover
  have c' : (univ : Set K) ⊆ ⋃ i : S, U i.val := by
    intro x hx
    obtain ⟨i,m,h⟩ := mem_iUnion₂.mp (c hx)
    exact mem_iUnion.mpr ⟨⟨i,m⟩,h⟩
  obtain ⟨ρ,sub⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ
    (fun i : S => U i.val) (fun i => o i.val) (locallyFinite_of_finite _) c'
  have sum (x : K) : ∑ i : S, ρ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  obtain ⟨v,m⟩ := ne
  obtain ⟨x,center⟩ := finite_barycentric_fixed cv (⟨v,m⟩:K) (fun i : S => i.val)
    (fun i x => ρ i x) (fun i => (ρ i).continuous) (fun i x => ρ.nonneg i x) sum
    (fun f hf => DifferentialGeometry.Topology.FixedPoint.exists_fixedPoint_closedBall_of_continuous f hf)
  obtain ⟨y,a⟩ := covers x
  let V (i : S) := if ρ i x = 0 then (y:X) else (i.val:X)
  have h (i : S) : V i ∈ Subtype.val '' {z : K | x ∈ U z} := by
    unfold V
    split
    · exact ⟨y,a,rfl⟩
    · rename_i b
      exact ⟨i.val,sub i (subset_closure (show x ∈ Function.support (ρ i) from b)),rfl⟩
  have e : (x:X) = ∑ i : S, ρ i x • V i := by
    rw [center]
    apply Finset.sum_congr rfl
    intro i _
    by_cases b : ρ i x = 0 <;> simp [V,b]
  have p := (closed x).sum_mem (t:=Finset.univ) (w:=fun i : S => ρ i x)
    (fun i _ => ρ.nonneg i x) (sum x) (fun i _ => h i)
  rw [←e] at p
  obtain ⟨z,f,d⟩ := p
  obtain rfl : z = x := Subtype.ext d
  exact ⟨z,f⟩

end Ricci5.Loop
