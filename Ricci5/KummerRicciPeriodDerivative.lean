import Ricci5.KummerPeriodGreenIntegral
import Ricci5.KummerMarkedDifferential

/-! Appendix B3. The marked period differential in the direction
of a linearized Ricci tensor vanishes on the closed fibre. The
geometric input consists of local normal representations, a smooth
Green current, the pairing realization and the variation hypotheses
of equation (4). -/
noncomputable section
open Bundle Manifold Set IsManifold MeasureTheory Filter
open scoped Manifold Topology Bundle ContDiff Matrix
namespace Ricci5.PeriodMoments.PeriodForm
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Type*} [TopologicalSpace L] {I : ModelWithCorners ℝ E L}
  {M : Type*} [TopologicalSpace M] [ChartedSpace L M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable (g : SmoothRiemannianMetric I M) (b : Frame I M)
  (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)

variable (D : RicciBackground M)

theorem integral_ricci_variation
    (p : ∀ x, CurrentAt g b X x (D.H x) (D.T x).field)
    {t : ℝ} (f : Family (riemannianVolumeMeasure (I:=I) (M:=M) g) t)
    (test_eq : ∀ x, J (f.A t x) (f.B x)=(D.T x).field.val)
    (ric : ∀ x, twiceRicci (D.H x).dd=f.v x+f.v x) :
    (∫ x, f.integrand x ∂riemannianVolumeMeasure (I:=I) (M:=M) g)=0 := by
  have eq (x : M) : tensorPair (twiceRicci (D.H x).dd) (D.T x).field.val=
      2*f.integrand x := by
    rw [ric,tensor_add,Family.integrand,test_eq,two_mul]
  have z := ricci_pair_integral g b X D p
  simp_rw [eq] at z
  rw [integral_const_mul] at z
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

open Ricci5.PeriodMoments.KummerGraph

theorem period_ricci_derivative_zero
    (p : ∀ x, CurrentAt g b X x (D.H x) (D.T x).field)
    {t V : ℝ} (f : Family (riemannianVolumeMeasure (I:=I) (M:=M) g) t)
    (test_eq : ∀ x, J (f.A t x) (f.B x)=(D.T x).field.val)
    (ric : ∀ x, twiceRicci (D.H x).dd=f.v x+f.v x)
    {B : Type*} [AddCommGroup B] [Module ℝ B] (m : Marking B)
    (hV : 0<V) (Ξ : ℝ → Coeff) (i : Fin 3)
    (rep : ∀ᶠ s in 𝓝 t,
      f.period s=m.Q ((-2*Real.sqrt (2*V)/16) •
        m.orthogonal (fun j => Ξ t j/Real.sqrt (2*V)))
        (m.plane (fun j => Ξ s j/Real.sqrt (2*V)) i)) :
    HasDerivAt (fun s => Ξ s i) 0 t := by
  have e := m.differential hV Ξ i f rep
  rwa [integral_ricci_variation g b X D p f test_eq ric,mul_zero] at e

end Ricci5.PeriodMoments.PeriodForm
