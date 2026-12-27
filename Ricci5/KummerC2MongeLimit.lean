import Ricci5.KummerPicardPositiveEnergy
import Ricci5.KummerPicardUniform

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Continuity of the genuine complex Monge–Ampère determinant in a
second coordinate jet. Positivity is retained at a nondegenerate limit. -/
noncomputable section
open Set Filter Function Topology Metric MeasureTheory
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric RealGeometry RadialHodge MetricRigidity

theorem ddc_at_two {f : C2 → ℝ} {p : C2} (h : ContDiffAt ℝ 2 f p) (u v : C2) :
    dOne (dc f) p ![u,v]=((fderiv ℝ (fderiv ℝ f) p v) (Complex.I • u)-
      (fderiv ℝ (fderiv ℝ f) p u) (Complex.I • v))/4 := by
  let J := ContinuousLinearMap.lsmul ℝ ℂ Complex.I (E:=C2)
  let L := (-(1/4:ℝ)) • (ContinuousLinearMap.compL ℝ C2 C2 ℝ).flip J
  have df := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have d : HasFDerivAt (dc f) (L.comp (fderiv ℝ (fderiv ℝ f) p)) p := L.hasFDerivAt.comp p df.hasFDerivAt
  rw [dOne_apply d.differentiableAt,d.fderiv]
  simp [L,J]; ring

theorem tendsto_potential_entries {y : Resolved} (F : SurfaceFrame y) {u : ℕ → Resolved → ℝ} {v : Resolved → ℝ}
    (sm : ∀ n, ContDiffAt ℝ 2 (inCoordinates F (u n)) F.parameter.val)
    (cv : ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val)
    (lim : Tendsto (fun n => fderiv ℝ (fderiv ℝ (inCoordinates F (u n))) F.parameter.val) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (inCoordinates F v)) F.parameter.val))) (a b : C2) :
    Tendsto (fun n => exactKahlerChart F (u n) ![a,b]) atTop (𝓝 (exactKahlerChart F v ![a,b])) := by
  let V := fderiv ℝ (fderiv ℝ (inCoordinates F v)) F.parameter.val
  have ev (w z : C2) : Continuous (fun q : C2 →L[ℝ] C2 →L[ℝ] ℝ => q w z) :=
    (ContinuousLinearMap.apply ℝ ℝ z).continuous.comp (ContinuousLinearMap.apply ℝ (C2 →L[ℝ] ℝ) w).continuous
  simp only [exactKahlerChart,ddc_at_two cv,ddc_at_two (sm _)]
  exact (((ev b (Complex.I • a)).tendsto V).comp lim |>.sub (((ev a (Complex.I • b)).tendsto V).comp lim)).div_const 4

theorem density_in_frame_of_entry_limit (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) {f : ℕ → Resolved → ℝ} {v : Resolved → ℝ}
    (L : ∀ a b, Tendsto (fun n => exactKahlerChart F (f n) ![a,b]) atTop
      (𝓝 (exactKahlerChart F v ![a,b]))) (t : ℝ) :
    Tendsto (fun n => densityInFrame P F (f n) t) atTop (𝓝 (densityInFrame P F v t)) := by
  have term (i j : Fin 4) := (tendsto_const_nhds (x:=t*baseForm P F ![oriented i,oriented j])).add (L (oriented i) (oriented j))
  simp only [densityInFrame,formPf,pf,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  exact ((((term 0 1).mul (term 2 3)).sub ((term 0 2).mul (term 1 3))).add ((term 0 3).mul (term 1 2))).div_const _

theorem density_of_entry_limit (P : BackgroundScale) {y : Resolved} {f : ℕ → Resolved → ℝ} {v : Resolved → ℝ}
    (L : ∀ a b, Tendsto (fun n => exactKahlerChart (P.frame y) (f n) ![a,b]) atTop
      (𝓝 (exactKahlerChart (P.frame y) v ![a,b]))) (t : ℝ) :
    Tendsto (fun n => mongeDensity P (f n) t y) atTop (𝓝 (mongeDensity P v t y)) :=
  density_in_frame_of_entry_limit P (P.frame y) L t

theorem positive_of_entry_limit (P : BackgroundScale) {y : Resolved} {f : ℕ → Resolved → ℝ} {v : Resolved → ℝ}
    (sm : ∀ n, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (f n)) (pos : ∀ n, PositivePotential P (f n))
    (L : ∀ a b, Tendsto (fun n => exactKahlerChart (P.frame y) (f n) ![a,b]) atTop
      (𝓝 (exactKahlerChart (P.frame y) v ![a,b]))) (target : 0<mongeDensity P v 1 y) :
    (hermitianCoefficients (potentialForm P (P.frame y) v)).positive := by
  let F := P.frame y
  let A := potentialForm P F v
  let U (n) := potentialForm P F (f n)
  have entries (i j : Fin 4) : Tendsto (fun n => upperEntry (U n) i j) atTop (𝓝 (upperEntry A i j)) := by
    exact (tendsto_const_nhds (x:=upperEntry (baseForm P F) i j)).add (L (oriented i) (oriented j))
  have h (n : ℕ) := potential_hermitian P (sm n) F
  have herm : HermitianEntries A := by
    refine ⟨tendsto_nhds_unique (entries 1 3) ((entries 0 2).congr (fun n => (h n).1.symm)),?_⟩
    exact tendsto_nhds_unique (entries 1 2) ((entries 0 3).neg.congr (fun n => (h n).2.symm))
  have den : 0<formPf (baseForm P F) := by rw [baseForm_pf]; exact Wirtinger.chart_hessian_det_pos P _ _
  change 0<formPf (1 • baseForm P F+exactKahlerChart F v)/formPf (baseForm P F) at target
  rw [one_smul] at target
  have det : 0<(hermitianCoefficients A).determinant := by
    rw [←formPf_hermitian herm]
    exact (div_pos_iff_of_pos_right den).mp target
  have first : 0≤(hermitianCoefficients A).a :=
    ge_of_tendsto (entries 0 1) (Eventually.of_forall (fun n => ((pos n y).1).le))
  refine ⟨lt_of_le_of_ne first (fun zero => ?_),det⟩
  have nz := Complex.normSq_nonneg (hermitianCoefficients A).off
  change 0<(hermitianCoefficients A).a*(hermitianCoefficients A).b-Complex.normSq (hermitianCoefficients A).off at det
  rw [←zero,zero_mul,zero_sub] at det
  linarith only [det,nz]

end Ricci5.Kummer.Forms
