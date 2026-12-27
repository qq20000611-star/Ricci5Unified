import Ricci5.CapStrongDerivative
import Ricci5.MovingCapMoments

/-! Variations in the material reference measure, locally around a
single observation. Both intervals contain zero. The time interval
can stop or start there. The bounds need only hold on this patch. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace Ricci5.PeriodMoments.Material
open Ricci5.Kummer.CapHeat
variable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}

structure Interval where
  carrier : Set ℝ
  convex : Convex ℝ carrier
  unique : UniqueDiffOn ℝ carrier
  zero : (0:ℝ) ∈ carrier

variable {I J : Interval}

/-- Pointwise derivatives of representatives with a common L² bound.
No common null set for the representatives of the classes is required. -/
structure Variation (I : Interval) (f d : ℝ → Lp E 2 μ) where
  u : ℝ → X → E
  v : ℝ → X → E
  B : X → ℝ
  finite : MemLp B 2 μ
  rep : ∀ r∈I.carrier, u r=ᵐ[μ] f r
  target : ∀ r∈I.carrier, v r=ᵐ[μ] d r
  diff : ∀ r∈I.carrier, ∀ x, HasDerivWithinAt (fun s => u s x) (v r x) I.carrier r
  bound : ∀ r∈I.carrier, ∀ x, ‖v r x‖≤B x

theorem Variation.strong {f d : ℝ → Lp E 2 μ} (h : Variation I f d) {r} (hr : r∈I.carrier) :
    HasDerivWithinAt f (d r) I.carrier r :=
  strong_derivWithin I.convex hr h.finite h.rep (h.target r hr) h.diff h.bound

structure Patch (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) (I J : Interval) where
  time : ℝ → Lp E 2 μ
  axis : ℝ → Lp E 2 μ
  dt : ℝ → Lp E 2 μ
  dz : ℝ → Lp E 2 μ
  dzz : ℝ → Lp E 2 μ
  meet : time 0=axis 0
  temporal : Variation I time dt
  first : Variation J axis dz
  second : Variation J dz dzz

namespace Patch
variable (q w : Patch E μ I J)

abbrev value := q.axis 0
def heat (c : ℝ) := q.dt 0-c • q.dzz 0

structure ZeroMoment : Prop where
  time : ∀ r∈I.carrier, (∫ x, ⟪q.time r x,w.time r x⟫ ∂μ)=0
  axis : ∀ r∈J.carrier, (∫ x, ⟪q.axis r x,w.axis r x⟫ ∂μ)=0

theorem zero_deriv {f : ℝ → ℝ} {d r : ℝ} (z : ∀ t∈I.carrier, f t=0)
    (h : HasDerivWithinAt f d I.carrier r) (hr : r∈I.carrier) : d=0 := by
  have h' : HasDerivWithinAt f 0 I.carrier r :=
    (hasDerivWithinAt_const r I.carrier (0:ℝ)).congr_of_mem z hr
  rw [← h.derivWithin (I.unique r hr),h'.derivWithin (I.unique r hr)]

theorem ZeroMoment.time_identity (h : q.ZeroMoment w) :
    ⟪q.value,w.dt 0⟫+⟪q.dt 0,w.value⟫=0 := by
  have e := zero_deriv (I:=I) (f:=fun r => ⟪q.time r,w.time r⟫)
    (fun r hr => (L2.inner_def _ _).trans (h.time r hr))
    ((q.temporal.strong I.zero).inner ℝ (w.temporal.strong I.zero)) I.zero
  rwa [q.meet,w.meet] at e

theorem ZeroMoment.axial_identity (h : q.ZeroMoment w) :
    ⟪q.value,w.dzz 0⟫+⟪q.dz 0,w.dz 0⟫+(⟪q.dz 0,w.dz 0⟫+⟪q.dzz 0,w.value⟫)=0 := by
  have d : ∀ r∈J.carrier, ⟪q.axis r,w.dz r⟫+⟪q.dz r,w.axis r⟫=0 := fun r hr =>
    zero_deriv (I:=J) (f:=fun s => ⟪q.axis s,w.axis s⟫)
      (fun s hs => (L2.inner_def _ _).trans (h.axis s hs))
      ((q.first.strong hr).inner ℝ (w.first.strong hr)) hr
  exact zero_deriv (I:=J) (f:=fun s => ⟪q.axis s,w.dz s⟫+⟪q.dz s,w.axis s⟫) d
    (((q.first.strong J.zero).inner ℝ (w.second.strong J.zero)).add
      ((q.second.strong J.zero).inner ℝ (w.first.strong J.zero))) J.zero

theorem ZeroMoment.heat_identity (h : q.ZeroMoment w) (c : ℝ) :
    ⟪q.value,w.heat c⟫+⟪q.heat c,w.value⟫+⟪(-2*c) • q.dz 0,w.dz 0⟫=0 := by
  simp only [heat,inner_sub_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right]
  linear_combination h.time_identity q w - c * h.axial_identity q w

end Patch

end Ricci5.PeriodMoments.Material
