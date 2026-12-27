import Ricci5.KummerCoupledHeatInterval
import DifferentialGeometry.Analysis.Parabolic.Dirichlet.CometricDifferenceFamily
import DifferentialGeometry.Analysis.Parabolic.Dirichlet.EnergyTrace

/-! Dirichlet energy solutions for coupled systems with a common principal
perturbation. Its norm is counted once per row; the lower-order terms
can mix every pair of components. -/
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped ContDiff Manifold NNReal BigOperators
namespace Ricci5.Parabolic
open DifferentialGeometry DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev DifferentialGeometry.Analysis.Sobolev.Hs
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]
variable {ι : Type*} [Fintype ι] (g : SmoothRiemannianMetric (𝓡∂ n) M)

private theorem opNorm_comp_contraction {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (b : F →L[ℝ] G) (c : E →L[ℝ] F) (cc : ‖c‖≤1) : ‖b.comp c‖≤‖b‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simpa using mul_le_mul_of_nonneg_left cc (norm_nonneg b))

theorem coupled_energy_solution {T₀ : ℝ} (h₀ : 0<T₀)
    (P : ℝ → DirichletHs g 1 →L[ℝ] DirichletHs g (-1))
    (pm : ∀ v, AEStronglyMeasurable (fun t => P t v) (timeMeasure T₀))
    (bound : ℝ≥0) (pb : ∀ t, ‖P t‖≤(bound:ℝ)) (small : bound<1)
    (B : ι → ι → ℝ → DirichletHs g 0 →L[ℝ] DirichletHs g (-1))
    (bm : ∀ i j v, AEStronglyMeasurable (fun t => B i j t v) (timeMeasure T₀))
    (C : ι → ι → ℝ≥0) (bc : ∀ i j t, ‖B i j t‖≤(C i j:ℝ)) :
    ∃ T : ℝ, 0<T ∧ T≤T₀ ∧
      ∀ (u₀ : ι → DirichletHs g 0) (f : ι → timeL2 (DirichletHs g (-1)) T),
        ∃ (u : ι → timeH1 (DirichletHs g (-1)) T)
          (H : ι → timeL2 (DirichletHs g 1) T) (L : ι → timeL2 (DirichletHs g 0) T), ∀ i,
          (u i).initial=dirichletHsInclusion (show (-1:ℝ)≤0 by norm_num) (u₀ i) ∧
          (fun t => dirichletHsInclusion (show (-1:ℝ)≤1 by norm_num) (H i t)) =ᵐ[timeMeasure T] (u i).toFun ∧
          (fun t => dirichletHsInclusion (show (-1:ℝ)≤0 by norm_num) (L i t)) =ᵐ[timeMeasure T] (u i).toFun ∧
          (u i).deriv =ᵐ[timeMeasure T] fun t =>
            dirichletBilinearFormToHs g (-dirichletEnergyForm g) (H i t) + P t (H i t) +
              (∑ j, B i j t (L j t))+f i t := by
  classical
  let ih := dirichletHsInclusion (g:=g) (show (1:ℝ)≤ -1+2 by norm_num)
  let il := dirichletHsInclusion (g:=g) (show (0:ℝ)≤ -1+1 by norm_num)
  let jl := dirichletHsInclusion (g:=g) (show (-1:ℝ)+1≤0 by norm_num)
  let A (i j : ι) : DirichletBlock g (-1) T₀ := {
    high := fun t => if i=j then (P t).comp ih else 0
    highMeas := fun v => by
      by_cases h : i=j
      · simpa only [if_pos h,ContinuousLinearMap.comp_apply] using pm (ih v)
      · simpa only [if_neg h,ContinuousLinearMap.zero_apply] using
          (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (0 : DirichletHs g (-1))) (timeMeasure T₀))
    highNorm := if i=j then bound else 0
    highBound := Eventually.of_forall fun t => by
      by_cases h : i=j
      · simpa [h] using (opNorm_comp_contraction (P t) ih (DirichletHs.dirichletHsInclusion_opNorm_le_one _)).trans (pb t)
      · simp only [if_neg h,NNReal.coe_zero]
        exact ContinuousLinearMap.opNorm_zero.le
    low := fun t => (B i j t).comp il
    lowMeas := fun v => bm i j (il v)
    lowNorm := C i j
    lowBound := Eventually.of_forall fun t =>
      (opNorm_comp_contraction (B i j t) il (DirichletHs.dirichletHsInclusion_opNorm_le_one _)).trans (bc i j t) }
  have row (i : ι) : (∑ j, ((A i j).highNorm:ℝ))≤bound := by
    change (∑ j, ((if i=j then bound else 0 : ℝ≥0):ℝ))≤bound
    rw [←NNReal.coe_sum]
    simp
  obtain ⟨T,hT,hTT,sol⟩ := exists_local_coupled_heat h₀ A bound small row
  refine ⟨T,hT,hTT,fun u₀ f => ?_⟩
  obtain ⟨u,V,W,res⟩ := sol (fun i => jl (u₀ i)) f
  let H (i : ι) := ih.compLpL 2 (timeMeasure T) (V i)
  let L (i : ι) := il.compLpL 2 (timeMeasure T) (W i)
  have hh : ∀ᵐ t ∂timeMeasure T, ∀ i, H i t=ih (V i t) := ae_all_iff.mpr (fun i => ih.coeFn_compLpL (V i))
  have hl : ∀ᵐ t ∂timeMeasure T, ∀ i, L i t=il (W i t) := ae_all_iff.mpr (fun i => il.coeFn_compLpL (W i))
  refine ⟨u,H,L,fun i => ?_⟩
  obtain ⟨init,high,low,pde⟩ := res i
  refine ⟨init.trans (DirichletHs.dirichletHsInclusion_trans_apply _ _ (u₀ i)).symm,?_,?_,?_⟩
  · filter_upwards [hh,high] with t he ht
    rw [he]; exact (DirichletHs.dirichletHsInclusion_trans_apply _ _ (V i t)).symm.trans ht
  · filter_upwards [hl,low] with t he ht
    rw [he]; exact (DirichletHs.dirichletHsInclusion_trans_apply _ _ (W i t)).symm.trans ht
  · filter_upwards [hh,hl,pde] with t h w eqn
    rw [eqn,h,←dirichletBilinearFormToHs_neg_energyForm_eq_laplacian]
    have diag : (∑ j, (A i j).high t (V j t)) = P t (ih (V i t)) := by
      rw [Finset.sum_eq_single i]
      · simp [A]
      · intro j _ hj
        simp [A,Ne.symm hj]
      · simp
    simp only [Finset.sum_add_distrib,diag,w]
    let d := dirichletBilinearFormToHs g (-dirichletEnergyForm g) (ih (V i t))
    let p := P t (ih (V i t))
    let b := ∑ j, B i j t (il (W j t))
    change d+(p+b+f i t)=d+p+b+f i t
    abel

end Ricci5.Parabolic
