import Ricci5.KummerCoreGradientRows

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The real Hodge rows of a potential on every flat exterior window. -/
noncomputable section
open Set Filter Function Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric FibreWeight Schauder ChartCompactness Wirtinger RealGeometry Concentration

private def ordinaryCoordinates : E ≃L[ℝ] C2 :=
  RealCoordinates.components.symm.toContinuousLinearEquiv

private theorem ordinaryCoordinates_apply (x : E) : ordinaryCoordinates x=complexCoordinates x := rfl

private theorem ordinary_axis (i : I) : ordinaryCoordinates (Pi.single i 1)=realAxes i := by
  change ((⟨(Pi.single i 1 : Fin 4 → ℝ) 0, (Pi.single i 1 : Fin 4 → ℝ) 1⟩ : ℂ), (⟨(Pi.single i 1 : Fin 4 → ℝ) 2, (Pi.single i 1 : Fin 4 → ℝ) 3⟩ : ℂ))=realAxes i
  fin_cases i <;> apply Prod.ext <;> apply Complex.ext <;> norm_num [Pi.single_apply,Fin.ext_iff,realAxes,axis]

private def componentMap (j : I) : C2 →L[ℝ] ℝ :=
  let r := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let s := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let t := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let v := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  ![r,-s,t,-v] j

private theorem componentMap_apply (p : C2) (j : I) : componentMap j p=coneComponent p j := by
  fin_cases j <;> rfl

private theorem component_partial (u : C2 → C2) (x : E) (hu : DifferentiableAt ℝ u (complexCoordinates x)) (i j : I) :
    LocalMetric.partialDeriv (fun y => coneComponent (u (complexCoordinates y)) j) i x=
      coneComponent (fderiv ℝ u (complexCoordinates x) (realAxes i)) j := by
  have hv : DifferentiableAt ℝ u (ordinaryCoordinates x) := hu
  have h := (componentMap j).hasFDerivAt.comp x (hv.hasFDerivAt.comp x ordinaryCoordinates.hasFDerivAt)
  have e : (fun y => coneComponent (u (complexCoordinates y)) j)=(componentMap j) ∘ u ∘ ordinaryCoordinates := by
    funext y; simp only [Function.comp_apply,componentMap_apply,ordinaryCoordinates_apply]
  rw [e,LocalMetric.partialDeriv]
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,ordinary_axis,componentMap_apply]
  rfl

private def flatHalf : Fin 2 → Fin 2 → ℂ := ![![1/2,0],![0,1/2]]

private theorem window_half (P : BackgroundScale) (t : Torus) (p : C2) :
    (fun i j => (chartInverse P (.window t) i j).val p)=flatHalf := by
  funext i j
  have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m i j) (chartInverse_matrix P (.window t) p)
  change (chartInverse P (.window t) i j).val p=_ at h
  rw [h]
  fin_cases i <;> fin_cases j <;> norm_num [BackgroundScale.chartMatrix,MetricRigidity.Form.matrix,
    MetricRigidity.Form.determinant,Matrix.adjugate_fin_two,Matrix.smul_apply,flatHalf]

private theorem window_symbol (D : C2 →L[ℝ] C2) (k : I) :
    FlatCone.rows (fun i j => coneComponent (D (realAxes i)) j) k=
      Annular.output (hodgeRows flatHalf D) k := by
  fin_cases k <;>
    simp (config := {decide := true}) only [FlatCone.rows,coneComponent,realAxes,Annular.output,
      ComplexChart.realOutput,hodgeRows,wirtingerJet,flatHalf,component,sign,Fin.sum_univ_two,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.head_cons,Matrix.tail_cons,if_true,if_false] <;>
    norm_num [Complex.mul_re,Complex.mul_im] <;> ring

theorem window_scaled_gradient_rows (P : BackgroundScale) (δ : ℝ) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (t : Torus) (x : E)
    (q : windowDomain t) (hq : q.val=complexCoordinates x) (ha : windowParam t q∈exterior P.S) (k : I) :
    (LocalPatch.window t).rows P δ (scalarGradient P (fun z => (f z:ℂ))) k x=
      if k=0 then 2*Forms.mongeLinear P f (windowParam t q) else 0 := by
  let w := scalarGradient P (fun z => (f z:ℂ))
  let u := representative w (.window t)
  have he := gradient_rows_eq_monge P hf ((ChartIndex.window t).atParam q) ha
  change hodgeRows (fun i j => (chartInverse P (.window t) i j).val q.val) (fderiv ℝ u q.val)=_ at he
  rw [window_half,hq] at he
  have dom : complexCoordinates x∈(ChartIndex.window t).domain := hq ▸ q.property
  have sm := ((scalarGradient_smooth P (realPotential_smooth hf) (.window t)) (complexCoordinates x) dom).contDiffAt
    ((ChartIndex.window t).domain_open.mem_nhds dom)
  change FlatCone.rows (fun i j => LocalMetric.partialDeriv (fun y => coneComponent (u (complexCoordinates y)) j) i x) k=_
  simp_rw [component_partial u x (sm.differentiableAt (by simp))]
  rw [window_symbol,he]
  simpa only [Annular.output,mul_zero,ChartIndex.param] using real_output_gradient (Forms.mongeLinear P f (windowParam t q)) k

end Ricci5.Kummer.Variational
