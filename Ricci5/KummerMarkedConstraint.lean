import Ricci5.CapVaryingBasis
import Ricci5.KummerPeriodTests

/-! Transferring the zero moment for the actual period tests on
both parameter curves through a point of the material equation. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.Operator
namespace Ricci5.PeriodMoments.KummerGraph
variable {B : Type*} [AddCommGroup B] [Module ℝ B]

open MeasureTheory Material
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} {I J : Material.Interval}
    {m : Marking B} {c : ℝ}

/-- The bilinear realization may vary with the parameter. Normalizing
scalars and cutoff factors common to the three tests can be included
in that realization. -/
structure Curve (m : Marking B) (c : ℝ) (I : Material.Interval)
    (q : ℝ → Fin 3 → Lp E 2 μ) (w : ℝ → Lp E 2 μ) where
  period : ℝ → Coeff
  positive : ∀ t∈I.carrier, 0<delta (period t)
  realize : ℝ → B →ₗ[ℝ] B →ₗ[ℝ] Lp E 2 μ
  represents : ∀ t∈I.carrier, m.unitTests (realize t) (period t)=q t
  moment : ∀ t∈I.carrier, testMap (m.periodTests (realize t) c (period t)) (w t)=0

theorem Curve.integral {q : ℝ → Fin 3 → Lp E 2 μ} {w : ℝ → Lp E 2 μ}
    (p : Curve m c I q w) (t) (ht : t∈I.carrier) (i) :
    (∫ y, inner ℝ (recombine (testMatrix c (p.period t)) (q t) i y) (w t y) ∂μ)=0 := by
  have h := p.moment t ht
  rw [m.recombination _ (p.positive t ht),p.represents t ht] at h
  rw [←testMap_integral,h]
  rfl

def constraint (hc : c≠0) {q : Fin 3 → Patch E μ I J} {w : Patch E μ I J}
    (t : Curve m c I (fun r i => (q i).time r) w.time)
    (z : Curve m c J (fun r i => (q i).axis r) w.axis)
    (e : t.period 0=z.period 0) : Constraint q w where
  A r := testMatrix c (t.period r)
  B r := testMatrix c (z.period r)
  meet := congrArg (testMatrix c) e
  timeRank r h := test_invertible hc (t.positive r h)
  axisRank r h := test_invertible hc (z.positive r h)
  time := t.integral
  axis := z.integral

end Ricci5.PeriodMoments.KummerGraph
