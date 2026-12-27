import Ricci5.KummerPhysicalGradientChart

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The quadratic determinant of a compact Kummer potential in precisely
the jets and the physical cubes used by the uniform Schauder estimate. -/
noncomputable section
open Function Set Filter Topology Metric
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder RealGeometry Forms FibreWeight HodgeAffine ChartCompactness Wirtinger Concentration Annular RadialHodge

private theorem shell_regular_near {P : BackgroundScale} {h : ℝ} {c : LocalPatch}
    (ok : Admissible P h c) {x : E} (hx : x∈closedBall (0:E) h) :
    ∀ᶠ v in 𝓝 x, ∀ b s r p, c=.shell b s r p → lead s (r • (p+ordinaryMap v))≠0 := by
  cases c with
  | core b s p => exact Filter.Eventually.of_forall (by rintro v b' s' r z H; cases H)
  | window t => exact Filter.Eventually.of_forall (by rintro v b' s' r z H; cases H)
  | shell b s r p =>
    have co : Continuous (fun v : E => lead s (r • (p+ordinaryMap v))) := by cases s <;> simp only [lead,Bool.false_eq_true,if_false,if_true] <;> fun_prop
    filter_upwards [co.continuousAt.eventually_ne (shell_lead ok hx)] with v hv
    intro b' s' r' p' he
    cases he
    exact hv

theorem param_of_coordinate {P : BackgroundScale} {h : ℝ} {c : LocalPatch}
    (ok : Admissible P h c) {x : E} (hx : x∈closedBall (0:E) h) {y : Resolved}
    (atc : AtCoordinate P y x c) : ∃ z : (patchIndex c).domain,
      (patchIndex c).param z=y ∧ patchCoordinates P c (ordinaryMap x)=z.val ∧ y∈(patchIndex c).active P.S := by
  cases c with
  | core b s p =>
    obtain ⟨z,rfl,e⟩ := atc
    refine ⟨z,rfl,?_,mem_univ _⟩
    simpa only [patchCoordinates,dil_tangent,core_location] using e
  | shell b s r p =>
    obtain ⟨z,rfl,e⟩ := atc
    refine ⟨z,rfl,?_,mem_univ _⟩
    simpa only [patchCoordinates,annular_location] using e
  | window t =>
    obtain ⟨z,rfl,e⟩ := atc
    obtain ⟨u,co,act⟩ := ok x hx
    have zu : z=u := Subtype.ext (e.symm.trans co.symm)
    subst u
    exact ⟨z,rfl,e,act⟩

private theorem patch_jet_in_frame {P : BackgroundScale} {δ h : ℝ} {c : LocalPatch}
    (ok : Admissible P h c) {x : E} (hx : x∈closedBall (0:E) h)
    {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f)
    {y : Resolved} (F : SurfaceFrame y) (idx : F.index=patchIndex c)
    (coord : patchCoordinates P c (ordinaryMap x)=F.parameter.val) :
    let v := c.values P δ (scalarGradient P (fun z => (f z:ℂ)))
    entryPf (kahlerJet (fun k l => chartGrad v k l x))=
      (patchGain P δ c)^2*(fderiv ℝ (patchCoordinates P c) (ordinaryMap x)).toLinearMap.det*
        formPf (exactKahlerChart F f) := by
  let T := patchCoordinates P c
  let φ := inCoordinates F f
  have hT := patchCoordinates_analytic ok hx
  have hφ : ContDiffAt ℝ (⊤:ℕ∞) φ (T (ordinaryMap x)) := by
    change ContDiffAt ℝ (⊤:ℕ∞) (inCoordinates F f) (patchCoordinates P c (ordinaryMap x))
    rw [coord]; exact smooth_inCoordinates hf F
  have fromF := gradient_pair_germ P hf F
  rw [←coord] at fromF
  have toF : ContinuousAt (T ∘ ordinaryMap) x := hT.continuousAt.comp ordinaryMap.continuousAt
  have Tnear := (hT.of_le (show (1:WithTop ℕ∞)≤⊤ from le_top)).eventually (by decide)
  have phiNear := (hφ.of_le (by simp : (1:WithTop ℕ∞)≤(⊤:ℕ∞))).eventually (by decide)
  have locally (j : I) : (c.values P δ (scalarGradient P (fun z => (f z:ℂ))) j)=ᶠ[𝓝 x]
      fun z => patchGain P δ c*(fderiv ℝ (φ ∘ T) (ordinaryMap z) (oriented j)/2) := by
    filter_upwards [shell_regular_near ok hx,toF.tendsto.eventually fromF,ordinaryMap.continuousAt.tendsto.eventually Tnear,
      toF.tendsto.eventually phiNear] with v reg rep ht hg
    have df := ht.differentiableAt (by norm_num)
    simp only [Function.comp_apply,T] at rep hg
    change DifferentiableAt ℂ T (ordinaryMap v) at df
    rw [physical_values_pull _ c reg j,←idx,rep _,fderiv_comp (f:=T) (g:=φ) (ordinaryMap v) (hg.differentiableAt (by norm_num)) (df.restrictScalars ℝ),
      df.fderiv_restrictScalars ℝ]
    rfl
  have ans := jet_pfaffian_chart hT hφ (patchGain P δ c) _ locally
  dsimp only
  simpa only [T,φ,coord,exactKahlerChart] using ans

private theorem frame_det (F : Frame) :
    (F.tangent.toLinearMap.restrictScalars ℝ).det=Complex.normSq (F.base*F.fibre) := by
  let B := Module.Basis.finTwoProd ℂ
  have val (v : C2) (i : Fin 2) : B.repr v i=![v.1,v.2] i := rfl
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,←LinearMap.det_toMatrix B,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,val,B,Frame.tangent_apply]

theorem jac_and_area {P : BackgroundScale} {h : ℝ} {c : LocalPatch}
    (ok : UnitCubes.Admissible P h c) {x : E} (hx : x∈closedBall (0:E) h) (δ : ℝ) :
    (patchGain P δ c)^2*((fderiv ℝ (patchCoordinates P c) (ordinaryMap x)).toLinearMap.det*
      Complex.normSq (patchIndex c).areaCoefficient)=(scalarRowFactor P δ c)^2 := by
  cases c with
  | window t => simp [patchCoordinates,patchGain,patchIndex,ChartIndex.areaCoefficient,scalarRowFactor]
  | core b s p =>
    have h := (core_map_deriv P b s p (ordinaryMap x)).restrictScalars ℝ
    rw [h.fderiv]
    have e : (((dilationFrame P.a).tangent.comp ((CenteredCap.adapted p).tangent.comp wide.tangent)).restrictScalars ℝ).toLinearMap.det=
        Complex.normSq ((dilationFrame P.a).base*(dilationFrame P.a).fibre)*
        (Complex.normSq ((CenteredCap.adapted p).base*(CenteredCap.adapted p).fibre)*Complex.normSq (wide.base*wide.fibre)) := by
      change LinearMap.det (((dilationFrame P.a).tangent.toLinearMap.restrictScalars ℝ).comp
        (((CenteredCap.adapted p).tangent.toLinearMap.restrictScalars ℝ).comp (wide.tangent.toLinearMap.restrictScalars ℝ)))=_
      rw [LinearMap.det_comp,LinearMap.det_comp,frame_det,frame_det,frame_det]
    rw [e,CenteredCap.adapted_det]
    cases s <;> norm_num [dilationFrame,wide,patchGain,patchIndex,ChartIndex.areaCoefficient,
      scalarRowFactor,Complex.normSq_div,Complex.normSq_ofReal] <;> ring
  | shell b s r p =>
    let A := fun u : C2 => r • (p+u)
    have df := ((encode_analytic s (shell_lead_of_unit_tests ok hx)).differentiableAt (by simp)).restrictScalars ℝ
    have dA : HasFDerivAt A (r • ContinuousLinearMap.id ℝ C2) (ordinaryMap x) :=
      ((hasFDerivAt_id (𝕜:=ℝ) (ordinaryMap x)).const_add p).const_smul r
    change (multiplier r δ)^2*((fderiv ℝ (encodeFlat s ∘ A) (ordinaryMap x)).toLinearMap.det*
      Complex.normSq (ChartIndex.cap b s).areaCoefficient)=(r^2*multiplier r δ)^2
    rw [fderiv_comp (g:=encodeFlat s) (f:=A) (ordinaryMap x) df dA.differentiableAt,dA.fderiv]
    change _*((LinearMap.det ((fderiv ℝ (encodeFlat s) (r • (p+ordinaryMap x))).toLinearMap.comp
      (r • LinearMap.id)))*_)=_
    rw [LinearMap.det_comp,Forms.encode_det s (shell_lead_of_unit_tests ok hx),LinearMap.det_smul]
    cases s <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_div,Module.finrank_prod] <;> ring

/-- Exact coordinate formula for the nonlinear error. It holds at every
point of every admissible cube, including both ends of the gluing annulus. -/
theorem quadratic_row_sample {P : BackgroundScale} {δ h : ℝ} {c : LocalPatch}
    (ok : Admissible P h c) {x : E} (hx : x∈closedBall (0:E) h) {y : Resolved}
    (atc : AtCoordinate P y x c) {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f) :
    let v := c.values P δ (scalarGradient P (fun z => (f z:ℂ)))
    entryPf (kahlerJet (fun k l => chartGrad v k l x))=
      (scalarRowFactor P δ c)^2*P.relativeDensity y*mongeDensity P f 0 y := by
  obtain ⟨z,rfl,coord,active⟩ := param_of_coordinate ok hx atc
  let F := (patchIndex c).atParam z
  have H := patch_jet_in_frame (δ:=δ) ok hx hf F rfl coord
  have B : formPf (baseForm P F)=P.relativeDensity ((patchIndex c).param z)*Complex.normSq (patchIndex c).areaCoefficient :=
    (baseForm_pf P F).trans (P.determinant_relative_to_area _ z active)
  rw [mongeDensity_in_frame P hf 0 F active]
  have nz : formPf (baseForm P F)≠0 := by rw [baseForm_pf]; exact (chart_hessian_det_pos P F.index F.parameter).ne'
  dsimp only at H ⊢
  rw [H]
  simp only [densityInFrame,zero_smul,zero_add]
  field_simp [nz]
  rw [B,←jac_and_area (UnitCubes.of_admissible ok) hx δ]
  ring

end Ricci5.Kummer.Variational
