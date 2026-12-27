import Ricci5.EguchiHansonBoltForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The north affine O(-2) coordinates on the regular Euler chart.  The
tangent formula is obtained by differentiating the actual coordinate map
along every line. The affine coordinate is held fixed only for the earlier
area-parameter derivative of the metric. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric EguchiHanson EguchiHanson.AngularForms

def phase (u : ℝ) : ℂ := Complex.exp ((u:ℂ)*Complex.I)

theorem phase_unit (u : ℝ) : Complex.normSq (phase u)=1 := by
  rw [Complex.normSq_eq_norm_sq,phase,Complex.norm_exp_ofReal_mul_I,one_pow]

theorem phase_curve {f : ℝ → ℝ} {u v t : ℝ} (hf : HasDerivAt f v t) (atp : f t=u) :
    HasDerivAt (fun s => phase (f s)) (phase u*((v:ℂ)*Complex.I)) t := by
  subst u
  exact (hf.ofReal_comp.mul_const Complex.I).cexp

def eulerPoint (a : ℝ) (x : Space4) : C2 :=
  ((Real.tan (x 1/2):ℂ)*phase (-x 2),
   ((discRoot a (x 0)*Real.cos (x 1/2)^2:ℝ):ℂ)*phase (x 3+x 2))

def eulerTangent (a : ℝ) (x v : Space4) : C2 :=
  let c := Real.cos (x 1/2)
  let s := Real.sin (x 1/2)
  let d := discRoot a (x 0)
  (phase (-x 2)*(((v 1/(2*c^2):ℝ):ℂ)-Complex.I*((s/c*v 2:ℝ):ℂ)),
   phase (x 3+x 2)*((((2*(x 0)^3/d*c^2*v 0-d*c*s*v 1):ℝ):ℂ)+
     Complex.I*((d*c^2*(v 3+v 2):ℝ):ℂ)))

theorem half_cos_pos {a : ℝ} {x : Space4} (hx : x∈EguchiHanson.chart a) : 0<Real.cos (x 1/2) := by
  apply Real.cos_pos_of_mem_Ioo
  exact ⟨by linarith [hx.2.1,Real.pi_pos],by linarith [hx.2.2]⟩

theorem eulerPoint_curve {a : ℝ} (ha : 0<a) {x : Space4} (hx : x∈EguchiHanson.chart a)
    {X : ℝ → Space4} {τ : ℝ} {v : Space4} (value : X τ=x)
    (jets : ∀ i, HasDerivAt (fun t => X t i) (v i) τ) :
    HasDerivAt (fun t => eulerPoint a (X t)) (eulerTangent a x v) τ := by
  have cpos := half_cos_pos hx
  have dpos := disc_pos ha hx.1
  have half := (jets 1).div_const 2
  have co := half.cos
  have ta := (Real.hasDerivAt_tan (x:=X τ 1/2) (by simpa only [value] using cpos.ne')).comp τ half
  have dd := (disc_deriv ha (show a<X τ 0 from value ▸ hx.1)).comp τ (jets 0)
  have ph₁ := phase_curve (jets 2).neg (by change -X τ 2= -x 2; rw [value])
  have ph₂ := phase_curve ((jets 3).add (jets 2)) (by change X τ 3+X τ 2=x 3+x 2; rw [value])
  have fst := ta.ofReal_comp.mul ph₁
  have snd := (dd.mul (co.pow 2)).ofReal_comp.mul ph₂
  apply (fst.prodMk snd).congr_deriv
  apply Prod.ext
  · dsimp only [eulerTangent,Function.comp_apply,Pi.neg_apply]
    rw [value,Real.tan_eq_sin_div_cos]
    push_cast
    field_simp [cpos.ne'] <;> ring
  · dsimp only [eulerTangent,Function.comp_apply,Pi.mul_apply,Pi.pow_apply,Pi.add_apply]
    rw [value]
    push_cast
    ring

theorem eulerPoint_line {a : ℝ} (ha : 0<a) {x : Space4} (hx : x∈EguchiHanson.chart a)
    (v : Space4) : HasDerivAt (fun t : ℝ => eulerPoint a (x+t • v)) (eulerTangent a x v) 0 := by
  apply eulerPoint_curve ha hx (by simp)
  intro i
  simpa using (((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (x i))

end Ricci5.Kummer.EHBolt
