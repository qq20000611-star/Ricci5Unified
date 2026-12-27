import Ricci5.KummerTestSource
import Ricci5.KummerApproximationTests
import Ricci5.KummerWeightAlgebra

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Completeness of the source norm defined by the weighted pointwise
and chart tests. A Cauchy sequence has a pointwise cluster form, and the
bounds on its tail differences pass to that same form on every chart. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric

variable {P : BackgroundScale} {ν α : ℝ}

/-- Every test is closed under pointwise convergence on tangent vectors.
The same bound need only hold eventually along the convergent filter. -/
theorem TestBound.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {U : ι → OneForm} {f : OneForm} {F : ℝ}
    (h : ∀ (y : Resolved) (w : SurfaceTangent y),
      Tendsto (fun n => U n y w) l (𝓝 (f y w)))
    (b : ∀ᶠ n in l, TestBound P ν α F (U n)) : TestBound P ν α F f := by
  obtain ⟨i,hi⟩ := b.exists
  refine ⟨hi.1,?_,SourceCharts.of_tendsto h (b.mono fun _ hn => hn.2.2)⟩
  apply (weight_test_iff P (ν+2) _ hi.1).mpr
  intro y w
  exact le_of_tendsto (h y w).norm
    (b.mono fun _ hn => (weight_test_iff P (ν+2) _ hn.1).mp hn.2.1 y w)

namespace TestSource

theorem eval_norm_le (f : TestSource P ν α) (y : Resolved) (w : SurfaceTangent y) :
    ‖toForm f y w‖ ≤ Real.sqrt ((fourth P.a y)^((-(ν+2))/2) * P.energy y w) * ‖f‖ := by
  rw [mul_comm]
  exact (weight_test_iff P (ν+2) _ (norm_nonneg f)).mp f.weight y w

/-- Testing against a fixed vector is a continuous linear functional. -/
def evalCLM (y : Resolved) (w : SurfaceTangent y) : TestSource P ν α →L[ℝ] ℂ :=
  let e : TestSource P ν α →ₗ[ℝ] ℂ := {
    toFun f := toForm f y w
    map_add' a b := by rw [map_add]; rfl
    map_smul' t a := by rw [map_smul]; rfl }
  e.mkContinuous (Real.sqrt ((fourth P.a y)^((-(ν+2))/2) * P.energy y w))
    (fun f => eval_norm_le f y w)

@[simp] theorem evalCLM_apply (f : TestSource P ν α) (y : Resolved)
    (w : SurfaceTangent y) : evalCLM y w f = toForm f y w := rfl

theorem evalCLM_bound (P : BackgroundScale) (ν α : ℝ)
    (y : Resolved) (w : SurfaceTangent y) :
    ‖(evalCLM y w : TestSource P ν α →L[ℝ] ℂ)‖ ≤
      Real.sqrt ((fourth P.a y)^((-(ν+2))/2) * P.energy y w) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun f => eval_norm_le f y w)

instance : CompleteSpace (TestSource P ν α) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨R,_,bd⟩ := cauchySeq_bdd hu
  have h (n : ℕ) : TestBound P ν α (R + ‖u 0‖) (toForm (u n)) := by
    apply (norm_le_iff (u n)).mp
    refine (norm_le_norm_sub_add (u n) (u 0)).trans (add_le_add ?_ le_rfl)
    simpa only [dist_eq_norm] using (bd n 0).le
  obtain ⟨l,hl,v,le,conv,_⟩ := form_cluster (fun n => (h n).2.1)
  have hv := TestBound.of_tendsto conv (.of_forall h)
  refine ⟨ofBound hv,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  rw [dist_eq_norm,norm_le_iff,map_sub,toForm_ofBound]
  apply TestBound.of_tendsto (U:=fun i => toForm (u n) - toForm (u i)) (l:=l)
  · exact fun y w => (conv y w).const_sub (toForm (u n) y w)
  · filter_upwards [(eventually_ge_atTop N).filter_mono le] with i hi
    rw [← map_sub,← norm_le_iff,← dist_eq_norm]
    exact (hN n hn i hi).le

end TestSource
end Ricci5.Kummer.RealGeometry
