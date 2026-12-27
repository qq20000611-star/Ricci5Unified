import Ricci5.KummerConeShellHodgeLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Transport of the annular C¹ limit and its flat equation to every
nonzero point of the Euclidean double cover. All rows are tested on the
physical sequence at fixed multiples of its original scale. -/
noncomputable section
open Set Filter Topology Metric Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness

def coneVector (w : C2 → C2) (x : E) : E := coneComponent (w (complexCoordinates x))

theorem complexCoordinates_add (x y : E) : complexCoordinates (x+y)=complexCoordinates x+complexCoordinates y := by
  apply Prod.ext <;> apply Complex.ext <;> rfl

theorem complexCoordinates_smul (c : ℝ) (x : E) : complexCoordinates (c • x)=c • complexCoordinates x := by
  change (Hopf.first (c • x),Hopf.second (c • x))=(c • Hopf.first x,c • Hopf.second x)
  apply Prod.ext <;> apply Complex.ext <;> simp [Hopf.first,Hopf.second,Complex.real_smul,Complex.mul_re,Complex.mul_im]

theorem coneComponent_smul (c : ℝ) (v : C2) : coneComponent (c • v)=c • coneComponent v := by
  funext j
  fin_cases j <;> simp [coneComponent,Complex.real_smul,Complex.mul_re,Complex.mul_im,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]

theorem rescaled_shell_vector {x : E} {c : ℝ} (hc : c≠0) (d : ℝ) (w : C2 → C2) (y : E) :
    shellVector (c⁻¹ • complexCoordinates x) (fun q => d • w (c • q)) y =
    d • coneVector w (x+c • y) := by
  simp only [shellVector,coneVector,complexCoordinates_add,complexCoordinates_smul,smul_add,
    smul_inv_smul₀ hc,coneComponent_smul]

private theorem affine_flat_jet (k : I) (D : E →L[ℝ] E) (c d : ℝ) :
    flatJetRow k (d • D.comp (c • ContinuousLinearMap.id ℝ E)) = (d*c)*flatJetRow k D := by
  fin_cases k <;> simp [flatJetRow,FlatCone.rows,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,Pi.smul_apply,smul_eq_mul] <;> ring

private theorem undo_shell_scaling {f g : E → E} {c d : ℝ} {x : E} (hc : c≠0) (hd : d≠0)
    (eqn : ∀ y, g y=d • f (x+c • y)) (hreg : ContDiffAt ℝ 1 g 0) (rows : ∀ k, flatJetRow k (fderiv ℝ g 0)=0) :
    ContDiffAt ℝ 1 f x ∧ ∀ k, flatJetRow k (fderiv ℝ f x)=0 := by
  let T (y : E) := c⁻¹ • (y-x)
  have orig : T x=0 := by simp [T]
  have recover : f = fun y => d⁻¹ • g (T y) := by
    funext y
    simp [eqn,T,smul_inv_smul₀ hc,inv_smul_smul₀ hd]
  have dT : HasFDerivAt T (c⁻¹ • ContinuousLinearMap.id ℝ E) x := by
    change HasFDerivAt (c⁻¹ • (fun y : E => id y-x)) _ x
    exact ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const x).const_smul c⁻¹
  have hT : ContDiffAt ℝ 1 T x := (contDiffAt_const (c:=c⁻¹)).smul (contDiffAt_id.sub (contDiffAt_const (c:=x)))
  have hg : ContDiffAt ℝ 1 g (T x) := orig.symm ▸ hreg
  have dG : HasFDerivAt g (fderiv ℝ g 0) (T x) := by rw [orig]; exact (hreg.differentiableAt (by norm_num)).hasFDerivAt
  rw [recover]
  refine ⟨(contDiffAt_const (c:=d⁻¹)).smul (hg.comp x hT),fun k => ?_⟩
  have jac := ((dG.comp x dT).const_smul d⁻¹).fderiv
  change flatJetRow k (fderiv ℝ (d⁻¹ • (g ∘ T)) x)=0
  rw [jac,affine_flat_jet,rows,mul_zero]

/-- The multiple is fixed before taking the limit. Bounds can depend on
the point, the multiple, the selected lift and the radius of its cylinder. -/
def ConeShellControl (P : ℕ → BackgroundScale) (r : ℕ → ℝ) (δ α : ℝ) (u : ℕ → OneForm) (b : Tip) : Prop :=
  ∀ c : ℝ, 0<c → ∀ (s : Bool) (z : C2), flatNorm z=1 → lead s z≠0 →
    PhysicalShellRows P (fun n => c*r n) δ α u b s z ∧ VanishingShellRows P (fun n => c*r n) δ u b s z

theorem ConeShellControl.subseq {P r δ α u b} (H : ConeShellControl P r δ α u b)
    {φ : ℕ → ℕ} (hm : StrictMono φ) : ConeShellControl (P ∘ φ) (r ∘ φ) δ α (u ∘ φ) b := by
  intro c hc s z hz hl
  obtain ⟨d,v⟩ := H c hc s z hz hl
  exact ⟨d.subseq hm,v.subseq hm⟩

theorem normalized_shell_unit {q : C2} (hq : q≠0) :
    flatNorm ((Real.sqrt (flatNorm q))⁻¹ • q)=1 := by
  have pos := flatNorm_positive hq
  rw [flatNorm_scale,inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']

theorem cone_limit_classical {P : ℕ → BackgroundScale} {r : ℕ → ℝ} {u : ℕ → OneForm} {δ M α : ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ n, 0<r n) (ha : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (b : Tip) (hα : 0<α) (hα' : α<1) (data : ConeShellControl P r δ α u b)
    {w : C2 → C2} (hv : ∀ s q, lead s q≠0 → Tendsto (fun n => coneNormal (r n) δ (u n) b s q) atTop (𝓝 (w q))) :
    ∀ x : E, x≠0 → ContDiffAt ℝ 1 (coneVector w) x ∧ ∀ k, flatJetRow k (fderiv ℝ (coneVector w) x)=0 := by
  intro x hx
  let q := complexCoordinates x
  have nq : q≠0 := fun e => hx (complexCoordinates.injective (e.trans (show complexCoordinates 0=0 from rfl).symm))
  let c := Real.sqrt (flatNorm q)
  have hc : 0<c := Real.sqrt_pos.mpr (flatNorm_positive nq)
  let z := c⁻¹ • q
  have nz : z≠0 := smul_ne_zero (inv_ne_zero hc.ne') nq
  let s := sideOf ⟨z,nz⟩
  have hl : lead s z≠0 := sideOf_valid ⟨z,nz⟩
  have unit : flatNorm z=1 := normalized_shell_unit nq
  have hz : z∈centers := by change 1/2≤flatNorm z ∧ flatNorm z≤2; rw [unit]; norm_num
  let d := c^(-δ)
  let v := fun p : C2 => d • w (c • p)
  have rad : Tendsto (fun n => c*r n) atTop (𝓝 0) := by simpa using hr.const_mul c
  have ratio : Tendsto (fun n => (P n).a/(c*r n)) atTop (𝓝 0) := by
    simpa only [div_mul_eq_div_div_swap,zero_div] using ha.div_const c
  have conv (p : C2) (valid : lead s p≠0) :
      Tendsto (fun n => coneNormal (c*r n) δ (u n) b s p) atTop (𝓝 (v p)) := by
    have ld : lead s (c • p)=c • lead s p := by cases s <;> rfl
    have source := hv s (c • p) (ld ▸ smul_ne_zero hc.ne' valid)
    exact (source.const_smul d).congr (fun n => (coneNormal_rescale hc (hp n) δ (u n) b s p).symm)
  obtain ⟨rows,zero⟩ := data c hc s z unit hl
  obtain ⟨reg,eqn⟩ := shell_limit_classical rad (fun n => mul_pos hc (hp n)) ratio hb b s hz hl hα hα' rows zero conv
  exact undo_shell_scaling hc.ne' (Real.rpow_pos_of_pos hc _).ne' (rescaled_shell_vector hc.ne' d w) reg eqn

end Ricci5.Kummer.Concentration
