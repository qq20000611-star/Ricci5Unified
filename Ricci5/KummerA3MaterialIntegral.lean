import Ricci5.KummerA3MaterialRates

/-! # Identifying the Hilbert pairing with integration against the reference measure -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
open scoped RealInnerProductSpace
namespace Fibre
variable {U E : Type*} [TopologicalSpace U] [CompactSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    {μ : Measure U} [IsFiniteMeasure μ]

def lift (μ : Measure U) [IsFiniteMeasure μ] : C(U,E) →L[ℝ] Lp E 2 μ :=
  ContinuousMap.toLp 2 μ ℝ

theorem ae (v : C(U,E)) : ⇑(lift μ v) =ᵐ[μ] v :=
  ContinuousMap.coeFn_toLp μ v

theorem pairing (q v : C(U,E)) : ⟪lift μ q,lift μ v⟫ = ∫ x, ⟪q x,v x⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae (μ:=μ) q,ae (μ:=μ) v] with x h k
  rw [h,k]

omit [SecondCountableTopology U] in
theorem finite (q v : C(U,E)) : Integrable (fun x => ⟪q x,v x⟫) μ :=
  (q.continuous.inner v.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable {s : Slab} {t z : ℝ}
abbrev read (μ : Measure U) [IsFiniteMeasure μ] (s : Slab) (q : Section U E) :=
  push s (lift μ) q

theorem read_eq (q : Section U E) (h : t ∈ closed s) (z : ℝ) :
    read μ s q t z = lift μ (q t z) := by rw [read,push,prolong,clip_id s h]

theorem read_inside (q : Section U E) (h : t ∈ Ioo s.lo s.hi) (z : ℝ) :
    read μ s q t z = lift μ (q t z) := read_eq _ (Ioo_subset_Icc_self h) _

theorem pair_eq (q v : Section U E) (h : t ∈ closed s) (z : ℝ) :
    ⟪read μ s q t z,read μ s v t z⟫ = ∫ x, ⟪q t z x,v t z x⟫ ∂μ := by
  rw [read_eq q h,read_eq v h,pairing]

theorem integral_constraint (q v : Section U E) (s : Slab) :
    Vanishes s (pair (read μ s q) (read μ s v)) ↔
      ∀ t ∈ Icc s.lo s.hi, ∀ z, ∫ x, ⟪q t z x,v t z x⟫ ∂μ = 0 := by
  refine forall_congr' fun t => forall_congr' fun h => forall_congr' fun z => ?_
  rw [pair,pair_eq q v (show t ∈ closed s from h)]

end Fibre

end Ricci5.Kummer.MovingCap
