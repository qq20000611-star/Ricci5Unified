import Ricci5.KummerHeatChangeLinear

/-! # Persistence of a frame and a time-preserving local inverse -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.HeatChange

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

theorem basis_near (o : Interior T α D) (h : ∀ i, high T α D (φ i)) (x : z ∈ D)
    (u : Bochner.invertible (jacobian φ z)) :
    ∀ᶠ y in 𝓝 z, Bochner.invertible (jacobian φ y) := by
  have d : low T α D (fun y => (mat (jacobian φ y)).det) :=
    o.rule.det (m:=fun y => mat (jacobian φ y))
      (fun i j y e => (h i y e).space j)
  have w := ((d z x).zero.cont o.frac).continuousAt (slab_mem o x)
  have e := w.eventually_ne ((Matrix.isUnit_iff_isUnit_det _).mp u).ne_zero
  exact e.mono fun _ l => (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr l)

theorem local_inverse (a : MapAt (moveTo φ) z) (b : Bochner.invertible (jacobian φ z)) :
    ∃ ψ : Ix → Field, ContDiffAt ℝ 1 (moveTo ψ) (moveTo φ z) ∧
      (∀ᶠ x in 𝓝 z, moveTo ψ (moveTo φ x) = x) ∧
      ∀ᶠ y in 𝓝 (moveTo φ z), moveTo φ (moveTo ψ y) = y := by
  obtain ⟨L,h⟩ := chart_d (a.c.differentiableAt one_ne_zero) b
  let f := a.c.localInverse (f':=L) h one_ne_zero
  have d : ContDiffAt ℝ 1 f (moveTo φ z) := a.c.to_localInverse h one_ne_zero
  have w := a.c.hasStrictFDerivAt' h one_ne_zero
  have k : ∀ᶠ x in 𝓝 z, f (moveTo φ x) = x :=
    HasStrictFDerivAt.eventually_left_inverse (f':=L) w
  have j : ∀ᶠ y in 𝓝 (moveTo φ z), moveTo φ (f y) = y :=
    HasStrictFDerivAt.eventually_right_inverse (f':=L) w
  let ψ : Ix → Field := fun i y => (f y).2 i
  have e : moveTo ψ =ᶠ[𝓝 (moveTo φ z)] f := by
    filter_upwards [j] with y p
    exact Prod.ext (show y.1 = (moveTo φ (f y)).1 from congrArg Prod.fst p.symm) rfl
  refine ⟨ψ,d.congr_of_eventuallyEq e,?_,?_⟩
  · filter_upwards [k,a.c.continuousAt.eventually e] with x v l using l.trans v
  filter_upwards [e,j] with y v l using (congrArg (moveTo φ) v).trans l

end Ricci5.HeatChange
