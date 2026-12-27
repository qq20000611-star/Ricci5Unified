import Ricci5.KummerB3MovingIntegral

/-! # One material time derivative suffices for the phase projection

The transverse and axial estimates do not supply a second time derivative
of the perturbation. Only the z variation uses the second-order motion.
The vanishing is required just to the right, including at the initial time. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.Operator
namespace Ricci5.Kummer.Projection.Tensor
open Set Filter Topology MeasureTheory
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

namespace Curve
variable {q : Curve} {s : ℝ}

structure FirstAt (q : Curve) (s : ℝ) : Prop where
  inverse : ∀ᶠ r in 𝓝 s, q.b r*q.g r = 1
  smooth : DifferentiableAt ℝ q.b s
  dg : HasDerivAt q.g (q.S s) s
  dZ : HasDerivAt q.Z (q.V s) s
  dh : HasDerivAt q.h (q.k s) s
  volume : HasDerivAt q.density ((q.b s*q.S s).trace*q.density s/2) s
  tf : (q.b s*q.S s).trace = 0

theorem At.first (a : q.At s) : q.FirstAt s :=
  ⟨a.inverse,a.smooth,a.dg,a.dZ,a.dh,a.volume,a.tf⟩

theorem FirstAt.derivative (a : q.FirstAt s) : HasDerivAt q.φ (q.φ' s) s := by
  have db := dual_derivative a.inverse a.dg a.smooth
  have dJ : HasDerivAt q.J (q.J' s) s := (db.fun_mul a.dZ).fun_mul db
  have h₀ := a.volume
  rw [a.tf,zero_mul,zero_div] at h₀
  exact (h₀.fun_mul (contract_derivative a.dh dJ)).congr_deriv (by simp [φ'])

end Curve

structure TimeMotion (μ : Measure X) (q : X → Curve) where
  U : Set ℝ
  domain : IsOpen U
  origin : 0 ∈ U
  jet : ∀ t ∈ U, ∀ x, (q x).FirstAt t
  ratio : ∀ x, (q x).density 0 = 1
  value : Joint (fun s x => (q x).φ s) U
  first : Joint (fun s x => (q x).φ' s) U
  constraint : ∀ t ∈ U, 0 ≤ t → (∫ x, (q x).φ t ∂μ) = 0

variable {q : X → Curve}
def Motion.toTime (m : Motion μ q) : TimeMotion μ q :=
  ⟨m.U,m.domain,m.origin,fun t h x => (m.jet t h x).first,
    m.ratio,m.value,m.first,fun t h _ => m.constraint t h⟩

theorem TimeMotion.first_zero (m : TimeMotion μ q) :
    Integrable (fun x => (q x).φ' 0) μ ∧ (∫ x, (q x).φ' 0 ∂μ) = 0 := by
  obtain ⟨a,b⟩ := differentiate (μ := μ) m.domain m.value m.first
    (fun t ht x => (m.jet t ht x).derivative) m.origin
  have e : (fun r => ∫ x, (q x).φ r ∂μ) =ᶠ[𝓝[≥] (0:ℝ)] fun _ => 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (m.domain.mem_nhds m.origin),
      self_mem_nhdsWithin] with t ht h
    exact m.constraint t ht h
  have z := (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem e
    (mem_Ici.mpr le_rfl)
  have k := uniqueDiffWithinAt_Ici 0
  exact ⟨a,(b.hasDerivWithinAt.derivWithin k).symm.trans (z.derivWithin k)⟩

end Ricci5.Kummer.Projection.Tensor
