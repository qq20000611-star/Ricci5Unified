import Ricci5.KummerB3ComponentClass
import Ricci5.KummerB3Directional

/-! # Genuine intersection coordinates and their derivatives -/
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
  [TopologicalSpace X] {m : Marking μ H ι κ}


namespace Cohomology
variable (q : Cohomology m) (i : ι) (β : κ → ℝ)

def value (G : End H) := component i β (q.read G).coord

def rate (m : Marking μ H ι κ) (i : ι) (β : κ → ℝ) : End H →L[ℝ] ℝ :=
  ∑ j, β j • probeAt (m.A i) (m.B j)

variable [CompleteSpace H]

theorem coordinate_integral {G : End H} (s : Density q.L G) (h : Elliptic G) :
    q.value i β G =
      ∫ x, wedge (m.F.val (m.negativeClass β) x) (m.F.val ((q.read G).self i) x) ∂μ := by
  let : CompleteSpace (m.F.exacts m.D) := (m.F.exacts_closed m.D).completeSpace_coe
  have z := (q.signature.frame s h).plus.harmonic i
  have t : q.L (m.negativeClass β) ∈ (m.F.exacts m.D)ᗮ := by
    rw [Marking.negativeClass,map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (q.basis.closedK j)
  rw [← q.star.cup,value,read,against_class t z.1,q.coordinate]

theorem differential :
    HasFDerivWithinAt (q.value i β) (rate m i β) {G | Density q.L G} 1 := by
  let : CompleteSpace (m.F.exacts m.D) := (m.F.exacts_closed m.D).completeSpace_coe
  exact HasFDerivWithinAt.fun_sum (u:=Finset.univ)
    (fun j _ => (q.signature.differential q.frame i j).const_smul (β j))

theorem derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → End H} {x : E} {f : E →L[ℝ] End H}
    (r : ∀ᶠ y in 𝓝 x, Density q.L (g y)) (e₀ : g x = 1) (d : HasFDerivAt g f x) :
    HasFDerivAt (q.value i β ∘ g) ((rate m i β).comp f) x := by
  let : CompleteSpace (m.F.exacts m.D) := (m.F.exacts_closed m.D).completeSpace_coe
  have a := HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _ =>
    (q.signature.derivative q.frame r e₀ d i j).const_smul (β j))
  convert! a using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [rate,_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply]

theorem metric_derivative (p : MetricPath m.F) :
    HasDerivAt (q.value i β ∘ p.G) (rate m i β (deriv p.G 0)) 0 := by
  have h := q.derivative i β (p.compatible q.star) p.center
    p.dG.self_of_nhds.hasFDerivAt
  exact h.hasDerivAt

variable {i β} {p : Axial → Matrix ι κ ℝ} {z : Axial} {c d : ℝ}
  {u : X → Point} {Z : X → Test}

theorem first_variation (h : Fibre μ H p z i β c d u Z) (b : Cohomology h.m)
    (r : MetricPath h.m.F) (W : X → Mat)
    (e : ∀ y, r.U 0 y = pull (h.test.E y) (W y)) :
    rate h.m i β (deriv r.G 0) = Du μ u Z W :=
  (b.metric_derivative i β r).unique (h.derivative (b.path r) W e)

end Cohomology

end Ricci5.Kummer.Projection.Tensor

