import Ricci5.KummerB3HodgeProjection
import Ricci5.KummerB3Presentation

/-! # B3 with the residual path constructed in the L² marking -/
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

/-- The residual in an orthonormal frame is a bounded measurable
symmetric matrix field on each compact fibre. No uniform bound in
the strip for its unscaled size is required. The proof constructs
the positive metric germ and the path of Hodge planes. -/
theorem b3_l2 [PreconnectedSpace X] (m : MarkedStrip a H p z i β c d u Z)
    (e : a.z = .diagonal Ω)
    (low : SmallData a.domain (fun y => u y.1 y.2))
    (chart : ∀ n x, Coordinate.Realizes (u n x))
    (full : ∀ n, TwoForms.Presentation (m.point n).m.F)
    (dir : ∀ n, TwoForms.Direction (fun x => pull ((m.point n).test.E x) (chart n x).horizontal)) :
    ∃ K ≥ 1, ∀ n,
      let W := fun x => (chart n x).horizontal
      let F := costAt a p z i β c u Z n
      let value := scalarOp (scalar i β p) (z n) (c n) (d n) - F
      |F| ≤ K * (a.w n).rhs ∧
      Du (a.μ n) (u n) (Z n) W = value ∧
      ∃ r : MetricPath (m.point n).m.F,
        r.g = (fun s x => 1 + s • pull ((m.point n).test.E x) (W x)) ∧
        (∀ᶠ s in 𝓝 0, ∀ x, (r.g s x).PosDef) ∧
        HasDerivAt ((m.point n).Q.value i β ∘ r.G) value 0 := by
  obtain ⟨_,proj,diff,K,k,b⟩ := b3_hodge m e low chart
  refine ⟨K,k,fun n => ?_⟩
  obtain ⟨r,g,v,a⟩ := (full n).realize (dir n)
  exact ⟨b n,proj n,r,g,a,diff n r (congrFun v)⟩

end Ricci5.Kummer
