import Ricci5.KummerResolutionCharts
import Mathlib.Analysis.Calculus.Deriv.Inv

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The flat complex area form extends through the exceptional divisor.
Coefficients and transition determinants are evaluated on the actual Fréchet
derivatives in the two affine charts of the resolution. -/
noncomputable section
namespace Ricci5.Kummer.CanonicalForm

abbrev C2 := ℂ × ℂ
def area (u v : C2) := u.1*v.2-u.2*v.1
def affineChange (p : C2) : C2 := (p.1⁻¹,p.1^2*p.2)
def squareCover (p : C2) : C2 := (p.1,p.2^2)
def northFlat (p : C2) : C2 := (p.2,p.1*p.2)
def southFlat (p : C2) : C2 := (p.1*p.2,p.2)

theorem squareCover_derivative (p u : C2) :
    fderiv ℂ squareCover p u = (u.1,2*p.2*u.2) := by
  have h := (hasFDerivAt_fst (𝕜:=ℂ) (p:=p)).prodMk ((hasFDerivAt_snd (𝕜:=ℂ) (p:=p)).pow 2)
  rw [show fderiv ℂ squareCover p = _ from h.fderiv]
  simp [add_mul,two_mul]
theorem northFlat_derivative (p u : C2) :
    fderiv ℂ northFlat p u=(u.2,p.1*u.2+p.2*u.1) := by
  have hf := hasFDerivAt_fst (𝕜:=ℂ) (p:=p)
  have hg := hasFDerivAt_snd (𝕜:=ℂ) (p:=p)
  rw [show fderiv ℂ northFlat p = _ from (hg.prodMk (hf.fun_mul hg)).fderiv]
  rfl
theorem southFlat_derivative (p u : C2) :
    fderiv ℂ southFlat p u=(p.1*u.2+p.2*u.1,u.2) := by
  have hf := hasFDerivAt_fst (𝕜:=ℂ) (p:=p)
  have hg := hasFDerivAt_snd (𝕜:=ℂ) (p:=p)
  rw [show fderiv ℂ southFlat p = _ from ((hf.fun_mul hg).prodMk hg).fderiv]
  rfl

theorem change_derivative {p : C2} (hp : p.1≠0) (u : C2) :
    fderiv ℂ affineChange p u = (-(p.1^2)⁻¹*u.1,p.1^2*u.2+p.2*(2*p.1*u.1)) := by
  have hf := hasFDerivAt_fst (𝕜:=ℂ) (p:=p)
  have hg := hasFDerivAt_snd (𝕜:=ℂ) (p:=p)
  have hinv := (hasDerivAt_inv hp).comp_hasFDerivAt p hf
  rw [show fderiv ℂ affineChange p=_ from (hinv.prodMk ((hf.pow 2).fun_mul hg)).fderiv]
  simp [two_mul,add_mul]

def chartForm (south : Bool) (u v : C2) : ℂ :=
  (if south then (1/2 : ℂ) else -(1/2 : ℂ))*area u v

theorem flat_form_north (p u v : C2) :
    area (fderiv ℂ northFlat p u) (fderiv ℂ northFlat p v) =
      chartForm false (fderiv ℂ squareCover p u) (fderiv ℂ squareCover p v) := by
  simp only [northFlat_derivative,squareCover_derivative,chartForm,Bool.false_eq_true,if_false,area]
  ring
theorem flat_form_south (p u v : C2) :
    area (fderiv ℂ southFlat p u) (fderiv ℂ southFlat p v) =
      chartForm true (fderiv ℂ squareCover p u) (fderiv ℂ squareCover p v) := by
  simp only [southFlat_derivative,squareCover_derivative,chartForm,if_true,area]
  ring

theorem change_area {p : C2} (hp : p.1≠0) (u v : C2) :
    area (fderiv ℂ affineChange p u) (fderiv ℂ affineChange p v) = -area u v := by
  rw [change_derivative hp,change_derivative hp]
  unfold area
  dsimp only
  field_simp [hp]
  ring
theorem chart_forms_agree {p : C2} (hp : p.1≠0) (u v : C2) :
    chartForm true (fderiv ℂ affineChange p u) (fderiv ℂ affineChange p v) = chartForm false u v := by
  simp [chartForm,change_area hp]

theorem chart_form_nonzero (s : Bool) : chartForm s (1,0) (0,1) ≠ 0 := by
  cases s <;> norm_num [chartForm,area]
theorem actual_overlap (b : Tip) (y : Resolved) (hn : y∈chartSet b false) (hs : y∈chartSet b true) (u v : C2) :
    coordinates b true y=affineChange (coordinates b false y) ∧
    chartForm true (fderiv ℂ affineChange (coordinates b false y) u)
      (fderiv ℂ affineChange (coordinates b false y) v) = chartForm false u v := by
  refine ⟨chart_transition b y hn hs,chart_forms_agree ?_ _ _⟩
  have e := (y.property b).1
  change Hopf.size (direction b y)=weight b (blowdown y)^2 at e
  have hw := cut_one hn.1.le
  change weight b (blowdown y)=1 at hw
  rw [hw,one_pow] at e
  have h := Hopf.overlap_slopes e hn.2.2.ne' (show 1-direction b y 0≠0 from hs.2.2.ne')
  change Hopf.slope (direction b y)≠0
  intro h0
  rw [h0,mul_zero] at h
  exact zero_ne_one h
end Ricci5.Kummer.CanonicalForm
