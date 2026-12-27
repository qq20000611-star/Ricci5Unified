import Ricci5.KummerCoreArithmetic
import Ricci5.KummerConeRescaledHodge
import Ricci5.KummerRegularExclusion

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local compactness and the homogeneous four-row equation at an actual
moving unit mark in the intermediate cone. -/
noncomputable section
open Set Filter Topology Metric Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness

private theorem lead_scale (s : Bool) (c : ℝ) (z : C2) : lead s (c • z)=c • lead s z := by cases s <;> rfl

theorem shell_equicontinuous {P : ℕ → BackgroundScale} {r : ℕ → ℝ} {u : ℕ → OneForm} {δ M α : ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ n, 0<r n) (ha : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (b : Tip) (hα : 0<α) (hα' : α<1) (data : ConeShellControl P r δ α u b) :
    TailEquicontinuous (fun n => puncturedCoeffs (r n) δ (u n) b) := by
  intro p ε he
  let c := Real.sqrt (flatNorm p.val)
  have hc : 0<c := Real.sqrt_pos.mpr (flatNorm_positive p.property)
  let z := c⁻¹ • p.val
  have nz : z≠0 := smul_ne_zero (inv_ne_zero hc.ne') p.property
  let s := sideOf ⟨z,nz⟩
  have hl := sideOf_valid (⟨z,nz⟩ : PuncturedLift)
  have unit : flatNorm z=1 := normalized_shell_unit p.property
  have hz : z∈centers := by change 1/2≤flatNorm z ∧ flatNorm z≤2; rw [unit]; norm_num
  have rad : Tendsto (fun n => c*r n) atTop (𝓝 0) := by simpa using hr.const_mul c
  have ratio : Tendsto (fun n => (P n).a/(c*r n)) atTop (𝓝 0) := by
    simpa only [div_mul_eq_div_div_swap,zero_div] using ha.div_const c
  obtain ⟨h,A,hh,hA,valid,est⟩ := shell_derivative_bounds rad (fun n => mul_pos hc (hp n)) ratio hb b s hz hl
    hα hα' (data c hc s z unit hl).1
  let x (v : PuncturedLift) : E := complexCoordinates.symm (c⁻¹ • v.val-z)
  have orig : x p=0 := by
    change complexCoordinates.symm (z-z)=0
    rw [sub_self]
    exact complexCoordinates.injective (by rw [Homeomorph.apply_symm_apply]; rfl)
  have point (v : PuncturedLift) : z+complexCoordinates (x v)=c⁻¹ • v.val := by
    dsimp only [x]; rw [Homeomorph.apply_symm_apply]; abel
  have cx : Continuous x := complexCoordinates.symm.continuous.comp (((continuous_const (y:=c⁻¹)).smul continuous_subtype_val).sub (continuous_const (y:=z)))
  let d := c^(-δ)
  have hd : d≠0 := (Real.rpow_pos_of_pos hc _).ne'
  let dec (v : E) := d⁻¹ • covectorOfComponents v
  have cdec : Continuous dec := (continuous_const (y:=d⁻¹)).smul covectorOfComponents_continuous
  obtain ⟨η,hη,small⟩ := Metric.continuous_iff.mp cdec 0 ε he
  let B := 4*(A/h)
  have hB : 0≤B := by dsimp [B]; positivity
  let m := min (h/2) (η/(B+1))
  have hm : 0<m := lt_min (half_pos hh) (div_pos hη (by positivity))
  let R := flatNorm p.val+1
  have hR : flatNorm p.val<R := lt_add_one _
  have openSet : IsOpen {v : PuncturedLift | ‖x v‖<m ∧ flatNorm v.val<R} :=
    (isOpen_lt cx.norm continuous_const).inter (isOpen_lt (flatNorm_continuous.comp continuous_subtype_val) continuous_const)
  have near := openSet.mem_nhds (x:=p) (show ‖x p‖<m ∧ flatNorm p.val<R by simpa [orig] using And.intro hm hR)
  obtain ⟨e,ep,fit⟩ := Metric.mem_nhds_iff.mp near
  have size : Tendsto (fun n => (r n)^2*R) atTop (𝓝 0) := by simpa using (hr.pow 2).mul_const R
  refine ⟨e,ep,?_⟩
  filter_upwards [est,size.eventually_lt_const core_sq_pos] with n hn tiny
  let f := shellReal (c*r n) δ b s z (u n)
  have identify (v : PuncturedLift) (hv : dist v p<e) :
      vectorize f (x v)=coneComponent (d • puncturedCoeffs (r n) δ (u n) b v) := by
    have good := fit hv
    have subset : x v∈closedBall (0:E) h := mem_closedBall_zero_iff.mpr
      (good.1.le.trans ((min_le_left _ _).trans (half_le_self hh.le)))
    have vl := valid _ subset
    rw [shell_location,point,lead_scale] at vl
    have ok : lead s v.val≠0 := fun eq => vl (by rw [eq,smul_zero])
    have dom : (r n)^2*flatNorm v.val<coreRadius^2 := (mul_le_mul_of_nonneg_left good.2.le (sq_nonneg _)).trans_lt tiny
    have chosen := normalized_lifts_equal (P n) δ (u n) b (hp n) ok (sideOf_valid v) dom
    funext j
    change shellReal (c*r n) δ b s z (u n) j (x v)=_
    rw [shell_components,point,coneNormal_rescale hc (hp n),smul_inv_smul₀ hc.ne',chosen]; rfl
  intro v hv
  have good := fit hv
  have origId := identify p (by simpa using ep)
  rw [orig] at origId
  have inside : x v∈closedBall (0:E) (h/2) := mem_closedBall_zero_iff.mpr (good.1.le.trans (min_le_left _ _))
  have delta := cube_difference hh hA hn.1 hn.2 inside
  change ‖vectorize f (x v)-vectorize f 0‖≤B*‖x v‖ at delta
  have prod : B*‖x v‖<η := by
    have H : ‖x v‖*(B+1)<η := (lt_div_iff₀ (show 0<B+1 by linarith)).mp (good.1.trans_le (min_le_right _ _))
    nlinarith [norm_nonneg (x v)]
  rw [identify v hv,origId] at delta
  have val := small _ (show dist (coneComponent (d • puncturedCoeffs (r n) δ (u n) b v)-
    coneComponent (d • puncturedCoeffs (r n) δ (u n) b p)) 0<η by rw [dist_zero_right]; exact delta.trans_lt prod)
  have recover (a b : C2) : dec (coneComponent (d • a)-coneComponent (d • b))=a-b := by
    simp only [dec,covectorOfComponents_sub,←smul_sub,inv_smul_smul₀ hd]
  have dz : dec 0=0 := by simp [dec,covectorOfComponents,Complex.ext_iff]
  rw [recover,dz,dist_zero_right] at val
  rw [dist_eq_norm]; exact val

/-- Physical shell residuals give a single C¹ homogeneous limiting field on
the punctured cover whose squared length at the moving mark equals one. -/
theorem marked_cone_hodge {P : ℕ → BackgroundScale} {δ M α : ℝ} {u : ℕ → OneForm} {y : ℕ → Resolved} (b : Tip)
    (s : Bool) {r : ℕ → ℝ} {z : ℕ → PuncturedLift} {p : PuncturedLift} (hz : Tendsto z atTop (𝓝 p))
    (sites : ∀ n, ConeSite (y n) b s (r n) (z n).val) (unit : ∀ n,mass (P n) δ (u n) (y n)=1)
    (hr : Tendsto r atTop (𝓝 0)) (ha : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hα : 0<α) (hα' : α<1) (data : ConeShellControl P r δ α u b) :
    ∃ (φ : ℕ → ℕ) (w : PuncturedLift → C2), StrictMono φ ∧
      ConvergesAround (fun n => puncturedCoeffs (r (φ n)) δ (u (φ n)) b) w ∧
      (∀ i q, lead i q≠0 → Tendsto (fun n => coneNormal (r (φ n)) δ (u (φ n)) b i q) atTop (𝓝 (extendPunctured w q))) ∧
      (∀ x : E, x≠0 → ContDiffAt ℝ 1 (coneVector (extendPunctured w)) x ∧
        ∀ k, flatJetRow k (fderiv ℝ (coneVector (extendPunctured w)) x)=0) ∧
      (∀ q : PuncturedLift, flatNorm (w q)≤M*(flatNorm q.val)^δ) ∧ flatNorm (w p)=1 ∧ w p≠0 := by
  have hp n := (sites n).1
  have compact := shell_equicontinuous hr hp ha hb b hα hα' data
  obtain ⟨φ,w,hm,H,charts,growth,length,nz⟩ := cone_field_at_mark b s hz sites unit hr ha hb compact
  exact ⟨φ,w,hm,H,charts,cone_limit_classical (P:=P ∘ φ) (u:=u ∘ φ) (hr.comp hm.tendsto_atTop) (fun n => hp (φ n))
    (ha.comp hm.tendsto_atTop) (fun n => hb _) b hα hα' (data.subseq hm) charts,growth,length,nz⟩

end Ricci5.Kummer.Concentration
