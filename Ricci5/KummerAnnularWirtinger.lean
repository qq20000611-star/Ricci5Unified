import Ricci5.KummerHodgeAffineSymbol

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local antiholomorphic derivatives in the two flat cover coordinates.
All identities use the real Fréchet derivative at the indicated point. -/
noncomputable section
namespace Ricci5.Kummer.Annular
open CanonicalForm CapMetric Wirtinger ChartCompactness

def bar (i : Fin 2) (f : C2 → ℂ) (p : C2) := (1/2:ℂ)*(fderiv ℝ f p (axis i)+
  Complex.I*fderiv ℝ f p (Complex.I • axis i))

theorem bar_scalar (i : Fin 2) (f : Scalar) (p : C2) : bar i f.val p=(B i f).val p := rfl

theorem bar_const (i : Fin 2) (c : ℂ) (p : C2) : bar i (fun _ => c) p=0 := by simp [bar]

theorem bar_add {p : C2} (i : Fin 2) {f g : C2 → ℂ} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    bar i (fun z => f z+g z) p=bar i f p+bar i g p := by
  simp only [bar,(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv,ContinuousLinearMap.add_apply]; ring

theorem bar_sub {p : C2} (i : Fin 2) {f g : C2 → ℂ} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    bar i (fun z => f z-g z) p=bar i f p-bar i g p := by
  simp only [bar,(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv,ContinuousLinearMap.sub_apply]; ring

theorem bar_mul {p : C2} (i : Fin 2) {f g : C2 → ℂ} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    bar i (fun z => f z*g z) p=bar i f p*g p+f p*bar i g p := by
  simp only [bar,(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

def delta (i j : Fin 2) : ℂ := if i=j then 1 else 0

theorem coord_val (p : C2) (j : Fin 2) : (coord j).val p=component p j := by fin_cases j <;> rfl

theorem bar_coord (i j : Fin 2) (p : C2) : bar i (fun z => component z j) p=0 := by
  rw [show (fun z => component z j)=(coord j).val from funext fun z => (coord_val z j).symm,bar_scalar,B_coord]
  rfl

theorem bar_conj (i j : Fin 2) (p : C2) : bar i (fun z => star (component z j)) p=delta i j := by
  rw [show (fun z => star (component z j))=(cj (coord j)).val from funext fun z => by simp [coord_val],bar_scalar]
  simp only [B,W_cj,Bool.not_true,Z_coord]
  split <;> simp_all [delta]

theorem flatNorm_smooth : ContDiff ℝ (⊤ : ℕ∞) flatNorm :=
  (normSq_smooth.comp contDiff_fst).add (normSq_smooth.comp contDiff_snd)

theorem bar_radius (i : Fin 2) (p : C2) : bar i (fun z => (flatNorm z:ℂ)) p=component p i := by
  let f := cj (coord 0)*coord 0+cj (coord 1)*coord 1
  have e : (fun z => (flatNorm z:ℂ))=f.val := by
    funext z
    simp [f,flatNorm,Complex.normSq_eq_conj_mul_self,coord_val,component]
  rw [e,bar_scalar]
  fin_cases i <;> simp [f,B,W_add,W_mul,W_cj,Z_coord,B_coord,coord_val,component]

theorem bar_radial {g : ℝ → ℝ} {c : ℝ} {p : C2} (h : HasDerivAt g c (flatNorm p)) (i : Fin 2) :
    bar i (fun z => (g (flatNorm z):ℂ)) p=(c:ℂ)*component p i := by
  have dr := (flatNorm_smooth.differentiable (by simp) p).hasFDerivAt
  have d₁ := Complex.ofRealCLM.hasFDerivAt.comp p (h.comp_hasFDerivAt p dr)
  have d₂ := Complex.ofRealCLM.hasFDerivAt.comp p dr
  rw [←bar_radius]
  unfold bar
  rw [show fderiv ℝ (fun z => (g (flatNorm z):ℂ)) p=_ from d₁.fderiv,
      show fderiv ℝ (fun z => (flatNorm z:ℂ)) p=_ from d₂.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,Complex.ofRealCLM_apply,
    smul_eq_mul,Complex.ofReal_mul]
  ring

theorem component_diff (j : Fin 2) (p : C2) : DifferentiableAt ℝ (fun z => component z j) p := by
  fin_cases j
  · exact differentiableAt_fst
  · exact differentiableAt_snd

theorem bar_component {w : C2 → C2} {p : C2} (hw : DifferentiableAt ℝ w p) (i j : Fin 2) :
    bar i (fun z => component (w z) j) p=wirtingerJet true i j (fderiv ℝ w p) := by
  fin_cases j
  · have h := (hasFDerivAt_fst (𝕜:=ℝ) (p:=w p)).comp p hw.hasFDerivAt
    change (1/2:ℂ)*(fderiv ℝ (Prod.fst ∘ w) p _+Complex.I*fderiv ℝ (Prod.fst ∘ w) p _)=_
    rw [h.fderiv]; rfl
  · have h := (hasFDerivAt_snd (𝕜:=ℝ) (p:=w p)).comp p hw.hasFDerivAt
    change (1/2:ℂ)*(fderiv ℝ (Prod.snd ∘ w) p _+Complex.I*fderiv ℝ (Prod.snd ∘ w) p _)=_
    rw [h.fderiv]; rfl

end Ricci5.Kummer.Annular
