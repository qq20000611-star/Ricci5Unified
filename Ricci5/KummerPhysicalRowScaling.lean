import Ricci5.KummerConcentrationExclusion

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Homogeneity of the physical Hodge measurements, including the scalar
action on the lifted one-form and on its Fréchet derivative. -/
noncomputable section
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness Wirtinger

theorem inLift_real_smul (c : ℝ) (u : OneForm) (b : Tip) (s : Bool) (p : C2) :
    inLift (c • u) b s p=c • inLift u b s p := by
  simp only [inLift,FibreWeight.coefficients,representative_smul,ContinuousLinearMap.comp_apply,covMap_apply,covPair]
  apply Prod.ext <;> simp [Complex.real_smul] <;> ring

theorem hodge_jet_smul (t : ℝ) (H : Fin 2 → Fin 2 → ℂ) (D : C2 →L[ℝ] C2) :
    hodgeRows H (t • D)=t • hodgeRows H D := by
  have comp (v : C2) (j : Fin 2) : component (t • v) j=(t:ℂ)*component v j := by
    fin_cases j <;> simp [component,Complex.real_smul]
  have jet (b : Bool) (i j : Fin 2) : wirtingerJet b i j (t • D)=(t:ℂ)*wirtingerJet b i j D := by
    simp only [wirtingerJet,ContinuousLinearMap.smul_apply,comp]; ring
  apply Prod.ext
  · simp [hodgeRows,jet,Complex.real_smul]; ring
  · simp only [hodgeRows,jet,Fin.sum_univ_two,Prod.smul_snd,Complex.real_smul]; ring

theorem real_output_smul (t : ℝ) (v : C2) (k : I) :
    ComplexChart.realOutput (t • v) k=t*ComplexChart.realOutput v k := by
  fin_cases k <;> simp [ComplexChart.realOutput,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,
    Matrix.tail_cons,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring

private theorem annular_output_smul (t : ℝ) (v : C2) (k : I) : output (t • v) k=t*output v k := by
  have e : ((1/2)*(t • v).1,(t • v).2)=t • ((1/2)*v.1,v.2) := by
    apply Prod.ext <;> simp [Complex.real_smul]
    ring
  rw [output,e,real_output_smul]; rfl

private theorem scale_derivative (t m : ℝ) (f : C2 → C2) (x : C2) :
    fderiv ℝ (fun q => m • (t • f q)) x=t • fderiv ℝ (fun q => m • f q) x := by
  have e : (fun q => m • (t • f q))=t • (fun q => m • f q) := by funext q; exact smul_comm .. 
  rw [e,fderiv_const_smul_field]; rfl

theorem physical_rows_smul (P : BackgroundScale) (δ t : ℝ) (u : OneForm) (c : LocalPatch) (k : I) (x : E) :
    c.rows P δ (t • u) k x=t*c.rows P δ u k x := by
  cases c with
  | core b s p =>
    simp only [LocalPatch.rows,CenteredCap.physicalRows,representative_smul,scale_derivative,hodge_jet_smul,real_output_smul]
    ring
  | shell b s r z =>
    simp only [LocalPatch.rows,Annular.physicalRows,inLift_real_smul,scale_derivative,hodge_jet_smul,annular_output_smul]
    ring
  | window v =>
    have eqn j : windowReal v (t • u) j=t • windowReal v u j := by
      funext y; simp [windowReal,representative_smul,coneComponent_smul]
    simp only [LocalPatch.rows,coordinateRows,← FlatCone.flatRowMap_apply,eqn,LocalMetric.partialDeriv,fderiv_const_smul_field,Pi.smul_apply,ContinuousLinearMap.smul_apply]
    exact (FlatCone.flatRowMap k).map_smul t _

end Ricci5.Kummer.Concentration
