import Ricci5.KummerB3Velocity

/-! # The nine-term estimate in value and scaled Hölder form -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator

open Graph
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace X]

variable {Ω : Type*} {a : Central Ω X} {i : ι} {β : κ → ℝ}
  {p : Axial → Matrix ι κ ℝ} {z : Ω → Axial} {c d : Ω → ℝ}
  {u : Ω → X → Point} {Z : Ω → X → Test}


def costAt (a : Central Ω X) (p : Axial → Matrix ι κ ℝ) (z : Ω → Axial)
    (i : ι) (β : κ → ℝ) (c : Ω → ℝ) (u : Ω → X → Point)
    (Z : Ω → X → Test) (n : Ω) :=
  forcing (a.μ n) p (z n) i β (c n) (u n) (Z n)

namespace Strip
variable (b : Strip a H p z i β c d u Z)
include b in
theorem quadratic
    (hp : MatBig a.z 1 (fun n => p (z n)))
    (hv : MatBig a.z a.rate (fun n => velocity p (z n))) :
    Big a.z a.rhs (fun n => c n * component i β (correction (p (z n)) (velocity p (z n)))) := by
  obtain ⟨S,k,r⟩ := b.compact
  have h := k.quadratic a.rate_nn r hp hv
  apply b.coefficient.left
  apply Big.sum a.rhs_nn
  intro j
  exact ((h i j).const_mul (β j)).mono (fun n => (a.rate_square n).le.trans (a.base_le n))

variable [CompactSpace X] [OpensMeasurableSpace X]

include b in
/-- The optional assumptions on P and ∂zP occur only in the
cohomological quadratic correction. -/
theorem estimate (low : SmallData a.domain (fun y => u y.1 y.2))
    (hp : MatBig a.z 1 (fun n => p (z n)))
    (hv : MatBig a.z a.rate (fun n => velocity p (z n))) :
    Big a.z a.rhs (costAt a p z i β c u Z) := by
  have hi (n) : Integrable (fun x => forcingDensity (u n x) (Z n x)) (a.μ n) := by
    let := b.finite n
    exact (b.atPoint n).forcing_integrable
  have e := a.integrate hi (b.data.quantitative b.test low)
  exact (e.const_mul (1/2)).sub (b.quadratic hp hv)

variable [PreconnectedSpace X]

include b in
/-- In the baseline estimate the two matrix bounds are proved. -/
theorem sup (e : a.z = .diagonal Ω)
    (low : SmallData a.domain (fun y => u y.1 y.2)) :
    ∃ K ≥ 1, ∀ n, |costAt a p z i β c u Z n| ≤ K * (a.w n).rhs := by
  obtain ⟨K,k⟩ := b.estimate low (b.graph_diag e) (b.velocity_diag e)
  exact ⟨K,k.pos,k.value⟩

variable [CompleteSpace H]
omit [PreconnectedSpace X] in
include b in
theorem projection (n : Ω) :
    Du (a.μ n) (u n) (Z n) (fun x => .of (u n x).residual) =
      scalarOp (scalar i β p) (z n) (c n) (d n) - costAt a p z i β c u Z n := by
  let := b.finite n
  let := b.support n
  exact (b.atPoint n).projection

omit [PreconnectedSpace X] in
theorem along (n : Ω) (r : PeriodPath (b.atPoint n).m)
    (e : ∀ x, r.U 0 x = pull ((b.atPoint n).test.E x) (.of (u n x).residual)) :
    HasDerivAt (r.coord i β)
      (scalarOp (scalar i β p) (z n) (c n) (d n) - costAt a p z i β c u Z n) 0 := by
  rw [← b.projection]
  exact (b.atPoint n).derivative r _ e

/-- B3 (1) and (2), uniform over the whole strip. -/
theorem baseline (e : a.z = .diagonal Ω)
    (low : SmallData a.domain (fun y => u y.1 y.2)) :
    (∀ n, Du (a.μ n) (u n) (Z n) (fun x => .of (u n x).residual) =
      scalarOp (scalar i β p) (z n) (c n) (d n) - costAt a p z i β c u Z n) ∧
    (∀ n, ∀ r : PeriodPath (b.atPoint n).m,
      (∀ x, r.U 0 x = pull ((b.atPoint n).test.E x) (.of (u n x).residual)) →
      HasDerivAt (r.coord i β)
        (scalarOp (scalar i β p) (z n) (c n) (d n) - costAt a p z i β c u Z n) 0) ∧
    ∃ K ≥ 1, ∀ n, |costAt a p z i β c u Z n| ≤ K * (a.w n).rhs :=
  ⟨b.projection,b.along,b.sup e low⟩

end Strip
end Ricci5.Kummer.Projection.Tensor
