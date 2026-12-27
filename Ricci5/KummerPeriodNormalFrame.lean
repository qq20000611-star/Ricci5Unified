import Ricci5.KummerPeriodStokes
import Ricci5.KummerPeriodRate
import DifferentialGeometry.Geometry.Connection.LocalFrameRegularity

/-! A local expansion in a frame normal at a single point recovers
the true covariant derivative of a smooth vector field. -/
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

structure NormalExtension (x : M) where
  e : Fin 4 → (y : M) → TangentSpace I y
  value : ∀ j, e j x=b x j
  diff : ∀ j, MDiffAt (T% (e j)) x
  parallel : ∀ i j, (leviCivitaConnectionOfMetric (I:=I) g) (e j) x (b x i)=0

theorem fieldDerivative_of_normal {x : M} (F : NormalExtension g b x)
    {f : Fin 4 → M → ℝ} {D : Mat4}
    (expansion : ∀ᶠ y in 𝓝 x, X y=∑ j, f j y • F.e j y)
    (d : ∀ i j, Rate (b x i) (f j) (D i j)) :
    fieldDerivative g b X x=D := by
  let cov := leviCivitaConnectionOfMetric (I:=I) g
  let P : Fin 4 → (y : M) → TangentSpace I y := fun j => f j • F.e j
  have df (j) := (d 0 j).1
  have dp (j) : MDiffAt (T% (P j)) x := (df j).smul_section (F.diff j)
  have ds : MDiffAt (T% ((Finset.univ : Finset (Fin 4)).sum P)) x := by
    simpa using MDifferentiableAt.sum_section
      (s := (Finset.univ : Finset (Fin 4))) (t := P) (fun j _ => dp j)
  have dx : MDiffAt (T% (fun y => X y)) x :=
    X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have eq : cov (fun y => X y) x=cov ((Finset.univ : Finset (Fin 4)).sum P) x := by
    apply cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq dx ds (by simp)
    filter_upwards [expansion] with y hy
    apply (tangentSpaceModelContinuousLinearEquiv (I:=I) y).injective
    simpa only [Finset.sum_apply,map_sum,tangentSpaceModelContinuousLinearEquiv_apply] using! hy
  have ev (i j) : cov (P j) x (b x i)=D i j • b x j := by
    have l := congr($(cov.isCovariantDerivativeOnUniv.leibniz
      (σ:=F.e j) (g:=f j) (x:=x) (F.diff j) (df j)) (b x i))
    have z : cov (F.e j) x (b x i)=0 := F.parallel i j
    simpa [P,z,F.value,(d i j).2] using l
  ext i j
  change (b x).repr (cov (fun y => X y) x (b x i)) j=D i j
  rw [eq,covariantDerivative_finset_sum_tangent cov _ P (b x i) dp]
  simp only [ev,map_sum,map_smul,Module.Basis.repr_self]
  simp [Finsupp.single_apply]

end Ricci5.PeriodMoments.PeriodForm
