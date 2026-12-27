import Ricci5.KummerA3Inverse
import Ricci5.KummerA3Density
import Ricci5.KummerA3Actions
import Ricci5.KummerA3LowerOrder
import Ricci5.KummerA3Stationary

/-! # A3 in physical coordinates. Uniform projected Dirichlet solution operators -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap

open MeasureTheory Ricci5.CapMoments
variable {A P X Y Z : ℕ → Type*} {s : Scales A} {a : Sites s P}
  [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
  [∀ n, NormedAddCommGroup (Z n)] [∀ n, NormedSpace ℝ (Z n)]
  {p : ∀ n, Problem (X n) (Y n) (Z n)} {K α : ℝ}
variable {ι H U E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace U] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : ∀ n, Material (p n) ι H}

/-- Formula in fixed material coordinates, summing the zeroth- and
    first-order kernel entries by enlarging the integration variable. -/
inductive LowerRows {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (N : X →L[ℝ] Z) (α : ℝ) : Prop
  | rows {D P Ω Γ : Type} [PseudoMetricSpace D] [CompactSpace D] [PseudoMetricSpace P]
      [MeasurableSpace Ω] (a : IntegralRows N α D P Ω Γ)

/-- The geometric and analytic constants can be enlarged to a common
    constant K. The fixed-strip kernel is deliberately excluded from
    this uniformity requirement. -/
structure Physical (s : Scales A) (m : ∀ n, Material (p n) ι H)
    (U E : Type*) [MeasurableSpace U] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (α K : ℝ) (n : ℕ) where
  charts : Set Box
  centers : ∀ b ∈ charts, ∃ x, b.a = s.a n x ∧ b.L = s.L n x ∧
    b.R = s.I n x ∧ b.A = s.A n x
  norm : ∀ v B, 0 ≤ B →
    (∀ b ∈ charts, ∀ i, BoxBound b.domain α (b.normalized (m n) i v) B) → ‖v‖ ≤ K*B
  density : ∀ b ∈ charts, ∀ i, Density (m n) b i U E α s.σ K (s.geo n)
  gram : Action (p n).G.symm.toContinuousLinearMap α K
  modes : Action (p n).M α K
  kernel : LowerRows (p n).N α

def Physical.truncation {n : ℕ} (v : Physical s m U E α K n)
    (ha : 0 < α) (hk : 0 < K) : Truncation s m U E α K n where
  boxes := {
    charts := v.charts
    norm := v.norm
    row := fun b h i => (v.density b h i).row hk.le
    slow := fun _ _ _ _ _ => rfl
    edge := fun _ _ _ _ _ => rfl
    defect := fun b h i _ _ => (v.density b h i).defect.budget
    gram := v.gram.bound hk.le }
  centers := v.centers
  modes := v.modes.bound hk.le
  lower := by
    cases v.kernel with
    | rows r => exact r.lower_order ha

/-- Projected moving-cap inverse, with the unscaled test bounds.
    The error is sup(a/L+(a/I)^(σ+2))+ε_geo. Both constants are
    independent of n and of the chosen right-hand side. -/
theorem moving_cap_heat_inverse [∀ n, Nonempty (A n)]
    [∀ n, CompleteSpace (X n)] [∀ n, CompleteSpace (Z n)]
    (hal : α ∈ Ioo (0:ℝ) 1) (hk : 0 < K)
    (q : ∀ n, Physical s m U E α K n)
    (u : Cylinders a p K) (geometry : u.Geometry) :
    Tendsto s.ε atTop (𝓝 0) ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀, ∀ n ≥ n₀,
      Inverse (m n) C (constant K s.σ) (s.ε n) :=
  projected_moving_cap_inverse hal hk (fun n => (q n).truncation hal.1 hk) u geometry
end Ricci5.Kummer.MovingCap
