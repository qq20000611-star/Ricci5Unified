import Ricci5.KummerB3
import Ricci5.KummerB3MappedFibre

/-! # B3 with the Hodge graph constructed in the fixed Hilbert marking -/
noncomputable section
open Set MeasureTheory Matrix Filter Topology
namespace Ricci5.Kummer
open Projection Projection.Tensor
variable {Ω X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [CompactSpace X] [OpensMeasurableSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {a : Central Ω X} {i : ι} {β : κ → ℝ} {p : Axial → Matrix ι κ ℝ}
  {z : Ω → Axial} {c d : Ω → ℝ} {u : Ω → X → Point} {Z : Ω → X → Test}


/-- Both projection identities refer to the Hodge period itself. An
arbitrary residual-direction metric germ may be used; no moving harmonic
representatives are needed as inputs. -/
theorem b3_hodge [PreconnectedSpace X] (m : MarkedStrip a H p z i β c d u Z)
    (e : a.z = .diagonal Ω)
    (low : SmallData a.domain (fun y => u y.1 y.2))
    (chart : ∀ n x, Coordinate.Realizes (u n x)) :
    (∀ n, HasFDerivWithinAt ((m.point n).Q.value i β)
      (Cohomology.rate (m.point n).m i β) {G | Projection.Graph.Density (m.point n).Q.L G} 1) ∧
    (∀ n, Du (a.μ n) (u n) (Z n) (fun x => (chart n x).horizontal) =
      scalarOp (scalar i β p) (z n) (c n) (d n) - costAt a p z i β c u Z n) ∧
    (∀ n, ∀ r : MetricPath (m.point n).m.F,
      (∀ x, r.U 0 x = pull ((m.point n).test.E x) (chart n x).horizontal) →
      HasDerivAt ((m.point n).Q.value i β ∘ r.G)
        (scalarOp (scalar i β p) (z n) (c n) (d n) - costAt a p z i β c u Z n) 0) ∧
    ∃ K ≥ 1, ∀ n, |costAt a p z i β c u Z n| ≤ K * (a.w n).rhs := by
  obtain ⟨proj,along,k⟩ := b3_flow m.strip e low chart
  exact ⟨fun n => (m.point n).Q.differential i β,proj,
    fun n r h => along n ((m.point n).Q.path r) h,k⟩

namespace Projection.Tensor.MarkedStrip
variable (m : MarkedStrip a H p z i β c d u Z)
  {g l : Axial → ℝ} {r : Axial → ℝ → ℝ}

omit [CompactSpace X] [OpensMeasurableSpace X] in
/-- Use the same residual curve on overlaps, expressed in the central
units of each observation. This provides records for the optional
Hölder, terminal and translated versions of B3. -/
theorem records (g₀ : ∀ n, c n = g (z n)) (l₀ : ∀ n, d n = l (z n))
    (chart : ∀ n x, Coordinate.Realizes (u n x))
    (path : ∀ n, MetricPath (m.point n).m.F)
    (along : ∀ n x, (path n).U 0 x = pull ((m.point n).test.E x) (chart n x).horizontal)
    (germ : ∀ n, r (z n) =ᶠ[𝓝 0] (m.point n).Q.value i β ∘ (path n).G) :
    Records m.strip g l r := by
  refine ⟨g₀,l₀,fun n => ⟨(m.point n).Q.path (path n),?_,germ n⟩⟩
  intro x
  simpa only [Coordinate.Realizes.horizontal_eq] using! along n x

end Projection.Tensor.MarkedStrip
end Ricci5.Kummer
