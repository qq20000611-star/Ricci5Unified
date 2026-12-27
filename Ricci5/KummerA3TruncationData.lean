import Ricci5.KummerA3FibreCompact

/-! # A3 truncation hypotheses expressed before any integration or compactness argument -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
variable {A P X Y Z : ℕ → Type*} {s : Scales A} {a : Sites s P}
  [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
  [∀ n, NormedAddCommGroup (Z n)] [∀ n, NormedSpace ℝ (Z n)]
  {p : ∀ n, Problem (X n) (Y n) (Z n)} {K α : ℝ}
open scoped RealInnerProductSpace
open Fibre
variable {U E : Type} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : Measure U} [IsFiniteMeasure μ] {ι : Type*}
variable {m : ∀ n, Model (p n) ι μ E}

/-- All symbols with fixed-strip constants are confined to strip.
    The uniform hypotheses are the pointwise Bounds, norming charts
    and matrix actions, exactly for the indicated material family. -/
structure SliceData (s : Scales A) (m : ∀ n, Model (p n) ι μ E)
    (α K : ℝ) (n : ℕ) where
  charts : Set Box
  centers : ∀ b ∈ charts, ∃ x, b.a = s.a n x ∧ b.L = s.L n x ∧
    b.R = s.I n x ∧ b.A = s.A n x
  norm : ∀ v B, 0 ≤ B →
    (∀ b ∈ charts, ∀ i, BoxBound b.domain α (b.normalized (m n).material i v) B) → ‖v‖ ≤ K*B
  bounds : ∀ b ∈ charts, ∀ i, Bounds (m n) b i α s.σ K (s.geo n)
  gram : Action (p n).G.symm.toContinuousLinearMap α K
  modes : Action (p n).M α K
  D : Type
  [metric : PseudoMetricSpace D]
  [compact : CompactSpace D]
  strip : (m n).Strip D α

def SliceData.truncation {n : ℕ} (v : SliceData s m α K n) (hk : 0 ≤ K) :
    Truncation s (fun n => (m n).material) U E α K n where
  boxes := {
    charts := v.charts
    norm := v.norm
    row := fun b h i => (v.bounds b h i).density.row hk
    slow := fun _ _ _ _ _ => rfl
    edge := fun _ _ _ _ _ => rfl
    defect := fun b h i _ _ => (v.bounds b h i).defect.budget
    gram := v.gram.bound hk }
  centers := v.centers
  modes := v.modes.bound hk
  lower := by
    let := v.metric
    let := v.compact
    exact v.strip.lower

theorem inverse_of_slices [∀ n, Nonempty (A n)] [∀ n, CompleteSpace (X n)]
    [∀ n, CompleteSpace (Z n)] (hal : α ∈ Ioo (0:ℝ) 1) (hk : 0 < K)
    (q : ∀ n, SliceData s m α K n) (u : Cylinders a p K) (g : u.Geometry) :
    Tendsto s.ε atTop (𝓝 0) ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀, ∀ n ≥ n₀,
      Inverse (m n).material C (constant K s.σ) (s.ε n) :=
  projected_moving_cap_inverse hal hk (fun n => (q n).truncation hk.le) u g

end Ricci5.Kummer.MovingCap
