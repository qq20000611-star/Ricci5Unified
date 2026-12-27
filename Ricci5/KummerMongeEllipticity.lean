import Ricci5.KummerChartDifferenceEquation
import Ricci5.KummerWedgeCoordinates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Positivity of the real symbol of the translated determinant equation
in every active K3 chart, with its actual holomorphic change of frame. -/
noncomputable section
open Set Function Matrix
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric MetricRigidity RealGeometry RadialHodge

theorem realGram_positive {A : Form} (hp : A.positive) : (realGram A).PosDef := by
  have pp : A.a*A.b>0 := by
    have h := hp.2
    unfold Form.determinant at h
    linarith only [h,Complex.normSq_nonneg A.off]
  have hb := pos_of_mul_pos_right pp hp.1.le
  have hdet : (adjForm A).determinant=A.determinant := by
    simp [adjForm,Form.determinant,mul_comm]
  have adj : (adjForm A).positive := ⟨hb,hdet.symm ▸ hp.2⟩
  have eqn : cofactorReal (adjForm A)=realGram A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cofactorReal,adjForm,realGram]
  rw [←eqn]; exact cofactorReal_posDef adj

private theorem eval_hermitian_axes {A : Two} (ha : HermitianEntries A) (i j : Fin 4) :
    twoEvaluation A (oriented i) (Complex.I • oriented j)=realGram (hermitianCoefficients A) i j := by
  let B := twoEvaluation A
  have ab : Complex.I • oriented 0=oriented 1 := by simp [oriented,Prod.smul_mk]
  have cd : Complex.I • oriented 2=oriented 3 := by simp [oriented,Prod.smul_mk]
  have ba : Complex.I • oriented 1= -oriented 0 := by rw [←ab,smul_smul,Complex.I_mul_I,neg_one_smul]
  have dc : Complex.I • oriented 3= -oriented 2 := by rw [←cd,smul_smul,Complex.I_mul_I,neg_one_smul]
  have g₁ : B (oriented 1) (oriented 3)=B (oriented 0) (oriented 2) := ha.1
  have g₂ : B (oriented 1) (oriented 2)= -B (oriented 0) (oriented 3) := ha.2
  have z (k : Fin 4) : B (oriented k) (oriented k)=0 := twoEvaluation_self _ _
  have sk (k l : Fin 4) : B (oriented k) (oriented l)= -B (oriented l) (oriented k) := twoEvaluation_skew .. 
  have ent (k l : Fin 4) : upperEntry A k l=B (oriented k) (oriented l) := rfl
  change B (oriented i) (Complex.I • oriented j)=_
  fin_cases i <;> fin_cases j <;>
    simp [ab,cd,ba,dc,realGram,hermitianCoefficients,ent,z,sk 1 0,sk 2 0,sk 3 0,
      sk 2 1,sk 3 1,sk 3 2,g₁,g₂]

private theorem expand_axes (v : C2) : (∑ k, RealCoordinates.components v k • oriented k)=v := by
  apply Prod.ext <;> apply Complex.ext <;> simp [Fin.sum_univ_four,RealCoordinates.components_apply,oriented,Complex.real_smul]

theorem eval_hermitian_positive {A : Two} (ha : HermitianEntries A) (hp : (hermitianCoefficients A).positive)
    {v : C2} (hv : v≠0) : 0<A ![v,Complex.I • v] := by
  let c := RealCoordinates.components v
  have nc : c≠0 := fun h => hv (RealCoordinates.components.map_eq_zero_iff.mp h)
  have e := (Matrix.posDef_iff_dotProduct_mulVec.mp (realGram_positive hp)).2 nc
  have ec : (∑ k, c k • (Complex.I • oriented k))=Complex.I • v := by
    simp_rw [smul_comm (c _) Complex.I]; rw [←Finset.smul_sum,expand_axes]
  change 0<twoEvaluation A v (Complex.I • v)
  calc
    0 < star c ⬝ᵥ (realGram (hermitianCoefficients A) *ᵥ c) := e
    _ = twoEvaluation A (∑ i, c i • oriented i) (∑ j, c j • (Complex.I • oriented j)) := by
      simp [dotProduct,mulVec,map_sum,eval_hermitian_axes ha,mul_comm,mul_assoc]
      apply Finset.sum_congr rfl; intro k _
      congr 1
      apply Finset.sum_congr rfl; intro l _
      have sym : realGram (hermitianCoefficients A) k l=realGram (hermitianCoefficients A) l k := by
        fin_cases k <;> fin_cases l <;> rfl
      rw [sym]
    _ = _ := by rw [expand_axes,ec]

theorem potential_positive_in_frame (P : BackgroundScale) {v : Resolved → ℝ} (pos : PositivePotential P v)
    {y : Resolved} (F : SurfaceFrame y) (ha : y∈F.index.active P.S)
    (sm : ∀ G : SurfaceFrame y, ContDiffAt ℝ 2 (inCoordinates G v) G.parameter.val) :
    (hermitianCoefficients (potentialForm P F v)).positive := by
  let G := P.frame y
  let L := fderiv ℂ (G.chart ∘ F.chart.symm) F.parameter.val
  have eqL : fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val=L.restrictScalars ℝ :=
    ((chart_change_hol F G).differentiableAt (by simp)).fderiv_restrictScalars ℝ
  have pull (a b : C2) : potentialForm P F v ![a,b]=potentialForm P G v ![L a,L b] := by
    unfold potentialForm
    rw [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.add_apply,
      baseForm_change P F G ha (P.frame_active _) a b,exactKahler_change_two F G (sm G) a b,eqL]
    rfl
  have nz : L (oriented 0)≠0 := by
    let w := F.components.symm (oriented 0)
    have p : F.components w=oriented 0 := F.components.apply_symm_apply _
    have q : G.components w=L (oriented 0) := by rw [F.components_change G,p]
    intro hz
    have vzero : w=0 := G.components.map_eq_zero_iff.mp (q.trans hz)
    have invalid : oriented 0=(0:C2) := p.symm.trans (by rw [vzero,map_zero])
    exact (by simp [oriented] : oriented 0≠(0:C2)) invalid
  have herm (J : SurfaceFrame y) : HermitianEntries (potentialForm P J v) :=
    (ddc_hermitian (P.potential_smooth _).contDiffAt).add (ddc_hermitian_two (sm J))
  have p₀ := eval_hermitian_positive (herm G) (pos y) nz
  have ab : Complex.I • oriented 0=oriented 1 := by simp [oriented,Prod.smul_mk]
  have first : 0<(hermitianCoefficients (potentialForm P F v)).a := by
    change 0<potentialForm P F v ![oriented 0,oriented 1]
    rw [pull,←ab,map_smul]
    exact p₀
  have detAt (J : SurfaceFrame y) (hj : y∈J.index.active P.S) :
      (hermitianCoefficients (potentialForm P J v)).determinant=mongeDensity P v 1 y*formPf (baseForm P J) := by
    rw [←formPf_hermitian (herm J),mongeDensity_in_frame_two P 1 J (sm J) hj,densityInFrame,one_smul,
      div_mul_cancel₀ _ (by rw [baseForm_pf]; exact (Wirtinger.chart_hessian_det_pos P _ _).ne')]
    rfl
  have bp (J : SurfaceFrame y) : 0<formPf (baseForm P J) := by
    rw [baseForm_pf]; exact Wirtinger.chart_hessian_det_pos P _ _
  have d := (pos y).2
  change 0<(hermitianCoefficients (potentialForm P G v)).determinant at d
  rw [detAt G (P.frame_active _)] at d
  exact ⟨first,(detAt F ha).symm ▸ mul_pos (pos_of_mul_pos_left d (bp G).le) (bp F)⟩

end Ricci5.Kummer.Forms
