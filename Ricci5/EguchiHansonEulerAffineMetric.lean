import Ricci5.EguchiHansonEulerAffineJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Pullback of the actual smooth bolt metric and its area derivative by
the Euler-to-affine map.  All tangent inputs are derivatives of that map. -/
noncomputable section
open Set Filter Topology Function Matrix
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric EguchiHanson EguchiHanson.AngularForms

private theorem double_sine (t : ℝ) : Real.sin t=2*Real.sin (t/2)*Real.cos (t/2) := by
  simpa only [show 2*(t/2)=t by ring] using Real.sin_two_mul (t/2)

private theorem double_cosine (t : ℝ) : Real.cos t=1-2*Real.sin (t/2)^2 := by
  have co := Real.cos_two_mul (t/2)
  rw [show 2*(t/2)=t by ring] at co
  linarith only [co,Real.sin_sq_add_cos_sq (t/2)]

private theorem phase_star (u : ℝ) : star (phase u)*phase u=1 := by
  change (starRingEnd ℂ) (phase u)*phase u=1
  rw [←Complex.normSq_eq_conj_mul_self,phase_unit,Complex.ofReal_one]

theorem euler_weight {a : ℝ} {x : Space4} (hx : x∈EguchiHanson.chart a) :
    CapMetric.weight (eulerPoint a x).1=1/Real.cos (x 1/2)^2 := by
  have cp := (half_cos_pos hx).ne'
  change 1+Complex.normSq ((Real.tan (x 1/2):ℂ)*phase (-x 2))=_
  rw [Complex.normSq_mul,phase_unit,mul_one,Complex.normSq_ofReal,Real.tan_eq_sin_div_cos]
  field_simp [cp]
  nlinarith only [Real.sin_sq_add_cos_sq (x 1/2)]

theorem euler_fibreSquare {a : ℝ} {x : Space4} (hx : x∈EguchiHanson.chart a) :
    fibreSquare (eulerPoint a x)=(discRoot a (x 0))^2 := by
  unfold fibreSquare
  rw [euler_weight hx]
  simp only [eulerPoint,Complex.normSq_mul,phase_unit,mul_one,Complex.normSq_ofReal]
  field_simp [(half_cos_pos hx).ne'] <;> ring

theorem euler_momentum {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈EguchiHanson.chart a) :
    momentum (a^2) (eulerPoint a x)=(x 0)^2 := by
  have pd : 0≤(x 0)^4-a^4 := sub_nonneg.mpr (pow_le_pow_left₀ ha.le hx.1.le 4)
  rw [momentum,euler_fibreSquare hx,discRoot,Real.sq_sqrt pd]
  rw [show (a^2)^2+((x 0)^4-a^4)=((x 0)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]

private theorem vertical_algebra (c s d k A B G H : ℂ) (u v : ℂ) (hc : c≠0) (hd : d≠0)
    (unit : star u*u=1) :
    (1/c^2)*(v*(2*k^3/d*c^2*A-d*c*s*B+Complex.I*(d*c^2*(H+G))))+
      2*(d*c^2*v)*(s/c*star u)*(u*(B/(2*c^2)-Complex.I*(s/c*G)))=
        v*(2*k^3/d*A+Complex.I*(d*(H+(1-2*s^2)*G))) := by
  calc
    _ = v*((1/c^2)*(2*k^3/d*c^2*A-d*c*s*B+Complex.I*(d*c^2*(H+G)))+
        2*(d*c^2)*(s/c)*(star u*u)*(B/(2*c^2)-Complex.I*(s/c*G))) := by ring
    _ = _ := by rw [unit]; field_simp [hc,hd]; ring

theorem vertical_euler {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈EguchiHanson.chart a) (v : Space4) :
    vertical (eulerPoint a x) (eulerTangent a x v)=phase (x 3+x 2)*
      (((2*(x 0)^3/discRoot a (x 0)*v 0:ℝ):ℂ)+Complex.I*
        ((discRoot a (x 0)*(v 3+Real.cos (x 1)*v 2):ℝ):ℂ)) := by
  have hc : ((Real.cos (x 1/2):ℝ):ℂ)≠0 := by exact_mod_cast (half_cos_pos hx).ne'
  have hd : ((discRoot a (x 0):ℝ):ℂ)≠0 := by exact_mod_cast (disc_pos ha hx.1).ne'
  unfold vertical coefficient
  rw [euler_weight hx,double_cosine (x 1)]
  simp only [eulerPoint,eulerTangent,Real.tan_eq_sin_div_cos,star_mul',Complex.star_def,
    map_mul,map_div,Complex.conj_ofReal]
  push_cast
  push_cast at hc
  exact vertical_algebra _ _ _ _ _ _ _ _ _ _ hc hd (phase_star _)

private theorem complex_components (a b : ℝ) :
    Complex.normSq ((a:ℂ)+Complex.I*(b:ℂ))=a^2+b^2 := by
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring

def sphereSquare (x v : Space4) := (x 0)^2/4*((v 1)^2+Real.sin (x 1)^2*(v 2)^2)
def fibreSquareEuler (a : ℝ) (x v : Space4) :=
  (radialLength a (x 0)*v 0)^2+(angularLength a (x 0) 2*(v 3+Real.cos (x 1)*v 2))^2

theorem euler_horizontal {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈EguchiHanson.chart a) (v : Space4) :
    momentum (a^2) (eulerPoint a x)/(CapMetric.weight (eulerPoint a x).1)^2*
      Complex.normSq (eulerTangent a x v).1=sphereSquare x v := by
  rw [euler_momentum ha hx,euler_weight hx]
  let c := Real.cos (x 1/2)
  let s := Real.sin (x 1/2)
  have hc : c≠0 := (half_cos_pos hx).ne'
  change _*Complex.normSq (phase (-x 2)*(((v 1/(2*c^2):ℝ):ℂ)-Complex.I*((s/c*v 2:ℝ):ℂ)))=_
  rw [Complex.normSq_mul,phase_unit,one_mul]
  rw [show (((v 1/(2*c^2):ℝ):ℂ)-Complex.I*((s/c*v 2:ℝ):ℂ))=
      ((v 1/(2*c^2):ℝ):ℂ)+Complex.I*((-(s/c*v 2):ℝ):ℂ) by push_cast; ring,complex_components]
  unfold sphereSquare
  rw [double_sine (x 1)]
  change (x 0)^2/(1/c^2)^2*((v 1/(2*c^2))^2+(-(s/c*v 2))^2)=
    (x 0)^2/4*((v 1)^2+(2*s*c)^2*(v 2)^2)
  field_simp [hc]; ring

theorem euler_vertical {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈EguchiHanson.chart a) (v : Space4) :
    1/(4*momentum (a^2) (eulerPoint a x))*Complex.normSq
      (vertical (eulerPoint a x) (eulerTangent a x v))=fibreSquareEuler a x v := by
  rw [euler_momentum ha hx,vertical_euler ha hx,Complex.normSq_mul,phase_unit,one_mul,complex_components]
  change _=((x 0)^2/discRoot a (x 0)*v 0)^2+(discRoot a (x 0)/(2*x 0)*(v 3+Real.cos (x 1)*v 2))^2
  field_simp [(ha.trans hx.1).ne',(disc_pos ha hx.1).ne']; ring

theorem metric_euler_pullback {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈EguchiHanson.chart a) (v : Space4) :
    metricSquare (a^2) (eulerPoint a x) (eulerTangent a x v)=sphereSquare x v+fibreSquareEuler a x v := by
  exact congrArg₂ (·+·) (euler_horizontal ha hx v) (euler_vertical ha hx v)

theorem scaleMode_euler_pullback {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈EguchiHanson.chart a) (v : Space4) :
    variation (a^2) (eulerPoint a x) (eulerTangent a x v)=modeAmplitude a (x 0)*
      (sphereSquare x v-fibreSquareEuler a x v) := by
  have m := momentum_sq (t:=a^2) (eulerPoint a x)
  rw [euler_momentum ha hx] at m
  have radial : (x 0)^4=a^4+fibreSquare (eulerPoint a x) := by nlinarith only [m]
  rw [variation,radial_match _ radial,euler_horizontal ha hx,euler_vertical ha hx]

end Ricci5.Kummer.EHBolt
