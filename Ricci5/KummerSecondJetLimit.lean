import Ricci5.KummerPotentialSeries
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The Hessian of a composite uses both jets of the potential when the
coordinate change is nonlinear. Both terms commute with a limit of jets. -/
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open Function Set Filter Topology
namespace Ricci5.Kummer.Variational

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def transportedHessian (D : V →L[ℝ] W) (H : V →L[ℝ] V →L[ℝ] W)
    (g : W →L[ℝ] ℝ) (B : W →L[ℝ] W →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ V W ℝ g).comp H +
    ((ContinuousLinearMap.compL ℝ V W ℝ).flip D).comp (B.comp D)

theorem hessian_comp {f : W → ℝ} {T : V → W} {p : V}
    (ht : ContDiffAt ℝ 2 T p) (hf : ContDiffAt ℝ 2 f (T p)) :
    fderiv ℝ (fderiv ℝ (f ∘ T)) p=transportedHessian (fderiv ℝ T p) (fderiv ℝ (fderiv ℝ T) p)
      (fderiv ℝ f (T p)) (fderiv ℝ (fderiv ℝ f) (T p)) := by
  have td := (ht.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have fd := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have te := (ht.of_le (show (1:WithTop ℕ∞)≤2 by norm_num)).eventually (by decide)
  have fe := (hf.of_le (show (1:WithTop ℕ∞)≤2 by norm_num)).eventually (by decide)
  have germ : fderiv ℝ (f ∘ T)=ᶠ[𝓝 p] fun q => (fderiv ℝ f (T q)).comp (fderiv ℝ T q) := by
    filter_upwards [te,ht.continuousAt.tendsto.eventually fe] with q hq hqt
    exact fderiv_comp q (hqt.differentiableAt (by norm_num)) (hq.differentiableAt (by norm_num))
  rw [germ.fderiv_eq]
  exact ((fd.hasFDerivAt.comp p (ht.differentiableAt (by norm_num)).hasFDerivAt).clm_comp td.hasFDerivAt).fderiv

set_option maxHeartbeats 1200000 in
theorem tendsto_hessian_comp {f : ℕ → W → ℝ} {v : W → ℝ} {T : V → W} {p : V}
    (ht : ContDiffAt ℝ 2 T p) (hf : ∀ n, ContDiffAt ℝ 2 (f n) (T p)) (hv : ContDiffAt ℝ 2 v (T p))
    (first : Tendsto (fun n => fderiv ℝ (f n) (T p)) atTop (𝓝 (fderiv ℝ v (T p))))
    (second : Tendsto (fun n => fderiv ℝ (fderiv ℝ (f n)) (T p)) atTop (𝓝 (fderiv ℝ (fderiv ℝ v) (T p)))) :
    Tendsto (fun n => fderiv ℝ (fderiv ℝ (f n ∘ T)) p) atTop (𝓝 (fderiv ℝ (fderiv ℝ (v ∘ T)) p)) := by
  let D := fderiv ℝ T p
  let H := fderiv ℝ (fderiv ℝ T) p
  have co : Continuous (fun q : (W →L[ℝ] ℝ) × (W →L[ℝ] W →L[ℝ] ℝ) => transportedHessian D H q.1 q.2) := by
    unfold transportedHessian
    fun_prop
  let q (n : ℕ) := (fderiv ℝ (f n) (T p),fderiv ℝ (fderiv ℝ (f n)) (T p))
  let qv := (fderiv ℝ v (T p),fderiv ℝ (fderiv ℝ v) (T p))
  let K := fun b : (W →L[ℝ] ℝ) × (W →L[ℝ] W →L[ℝ] ℝ) => transportedHessian D H b.1 b.2
  have pq : Tendsto q atTop (𝓝 qv) := first.prodMk_nhds second
  have ck : Tendsto K (𝓝 qv) (𝓝 (K qv)) := co.tendsto qv
  rw [hessian_comp ht hv]
  exact (ck.comp pq).congr (fun n => (hessian_comp ht (hf n)).symm)

theorem hessian_germ {f g : V → ℝ} {p : V} (e : f=ᶠ[𝓝 p] g) :
    fderiv ℝ (fderiv ℝ f) p=fderiv ℝ (fderiv ℝ g) p := (e.fderiv (𝕜:=ℝ)).fderiv_eq

theorem tendsto_of_summable_steps {U : Type*} [NormedAddCommGroup U] [CompleteSpace U]
    {s b : ℕ → U} (ini : s 0=0) (inc : ∀ n, b n=s (n+1)-s n) (summ : Summable b) :
    Tendsto s atTop (𝓝 (∑' n, b n)) := by
  have eqn (n : ℕ) : ∑ k ∈ Finset.range n, b k=s n := by simp_rw [inc]; rw [Finset.sum_range_sub,ini,sub_zero]
  simpa only [eqn] using summ.hasSum.tendsto_sum_nat

end Ricci5.Kummer.Variational
