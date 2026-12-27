import Ricci5.KummerPatchDescent
import Ricci5.KummerTestComplete
import Ricci5.KummerPatchPointwise

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Continuous linear readings of the source in fixed charts. Convergence
in the source norm implies convergence against each tangent vector, which
suffices for all the coordinate formulas. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

def TestSource.patchReadCLM (P : BackgroundScale) (A : SchauderPatch) (ν α : ℝ) (x : E) :
    TestSource P ν α →L[ℝ] E where
  toLinearMap := ((LinearMap.proj x : (E → E) →ₗ[ℝ] E).comp
    (patchReadLinear P A (ν+2))).comp TestSource.toForm
  cont := by
    apply continuous_iff_seqContinuous.mpr
    intro f u h
    have lim (y : Resolved) (v : SurfaceTangent y) :
        Tendsto (fun n => TestSource.toForm (f n) y v) atTop
          (𝓝 (TestSource.toForm u y v)) :=
      ((TestSource.evalCLM y v).continuous.tendsto u).comp h
    exact A.read_tendsto P (ν+2) lim x

@[simp] theorem TestSource.patchReadCLM_apply (P : BackgroundScale) (A : SchauderPatch)
    (ν α : ℝ) (x : E) (f : TestSource P ν α) :
    TestSource.patchReadCLM P A ν α x f = A.read P (ν+2) (TestSource.toForm f) x := rfl

theorem read_clm {P : BackgroundScale} {p : Resolved → SchauderPatch} {δ : ℝ}
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (ν α : ℝ) (y : Resolved) (x : E)
    (hx : x ∈ ball (p y).center δ) (j : I) :
    ∃ T : TestSource P ν α →L[ℝ] ℝ, ∀ f,
      T f = (p y).read P (ν+2) (TestSource.toForm f) x j := by
  obtain ⟨z,L,e⟩ := patch_transition valid hd (ν+2) y hx
  let V := TestSource.patchReadCLM P (p z) ν α (p z).center
  refine ⟨(ContinuousLinearMap.proj j).comp (L.toContinuousLinearMap.comp V),?_⟩
  intro f
  rw [e]
  rfl

end Ricci5.Kummer.RealGeometry
