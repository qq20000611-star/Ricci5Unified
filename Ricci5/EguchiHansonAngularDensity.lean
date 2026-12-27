import Ricci5.EguchiHansonEulerAngular

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The two angular TT tests in the fixed affine chart. Their raised quadratic
forms have only a scalar radial dependence on the logarithmic area. -/
noncomputable section
open Set Filter Function Topology
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric

def angularComponent (j : Bool) (p ξ : C2) : ℝ :=
  if j then -(raisedAngular p ξ).re else -(raisedAngular p ξ).im

def angularTest (j : Bool) (u : ℝ) (p ξ : C2) := testWeight u p*angularComponent j p ξ
def angularFirst (j : Bool) (u : ℝ) (p ξ : C2) := -2*share u p*angularTest j u p ξ
def angularSecond (j : Bool) (u : ℝ) (p ξ : C2) := 4*share u p*(2*share u p-1)*angularTest j u p ξ

theorem angularTest_actual (j : Bool) {u a r : ℝ} (scale : Real.exp u=a^2) (p ξ : C2)
    (radial : r^4=a^4+fibreSquare p) :
    angularTest j u p ξ=(1/r^4)*(if j then -(angularPair p (raisedVector u p ξ)).re
      else -(angularPair p (raisedVector u p ξ)).im) := by
  rw [angularTest,angularComponent,angularPair_raised,testWeight_radial scale p radial]

private theorem weight_deriv (u : ℝ) (p : C2) :
    HasDerivAt (fun t => testWeight t p) (-2*share u p*testWeight u p) u := by
  have den := (add_pos_of_pos_of_nonneg (sq_pos_of_pos (Real.exp_pos u)) (fibreSquare_nonneg p)).ne'
  have d := ((Real.hasDerivAt_exp u).pow 2).add_const (fibreSquare p)
  apply ((hasDerivAt_const u (1:ℝ)).div d den).congr_deriv
  dsimp [testWeight,share]; field_simp [den] <;> ring

private theorem share_jet (u : ℝ) (p : C2) :
    HasDerivAt (fun t => share t p) (2*share u p*(1-share u p)) u := by
  have d := (Real.hasDerivAt_exp u).pow 2
  have den := (add_pos_of_pos_of_nonneg (sq_pos_of_pos (Real.exp_pos u)) (fibreSquare_nonneg p)).ne'
  apply (d.div (d.add_const (fibreSquare p)) den).congr_deriv
  dsimp [share]; field_simp [den] <;> ring

theorem angularTest_deriv (j : Bool) (u : ℝ) (p ξ : C2) :
    HasDerivAt (fun t => angularTest j t p ξ) (angularFirst j u p ξ) u ∧
    HasDerivAt (fun t => angularFirst j t p ξ) (angularSecond j u p ξ) u := by
  have one : HasDerivAt (fun t => angularTest j t p ξ) (angularFirst j u p ξ) u := by
    apply ((weight_deriv u p).mul_const (angularComponent j p ξ)).congr_deriv
    dsimp [angularFirst,angularTest]; ring
  refine ⟨one,?_⟩
  apply (((share_jet u p).const_mul (-2)).mul one).congr_deriv
  dsimp [angularFirst,angularSecond]; ring

theorem angular_bounds (j : Bool) (u : ℝ) (p ξ : C2) :
    |angularTest j u p ξ|≤testWeight u p*dualEnergy u p ξ ∧
    |angularFirst j u p ξ|≤2*(testWeight u p*dualEnergy u p ξ) ∧
    |angularSecond j u p ξ|≤4*(testWeight u p*dualEnergy u p ξ) := by
  have wb : 0≤testWeight u p := (one_div_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (Real.exp_pos u)) (fibreSquare_nonneg p))).le
  have comp : |angularComponent j p ξ|≤dualEnergy u p ξ := by
    cases j <;> simp only [angularComponent,Bool.false_eq_true,ite_false,ite_true,abs_neg]
    · exact (Complex.abs_im_le_norm _).trans (raisedAngular_bound u p ξ)
    · exact (Complex.abs_re_le_norm _).trans (raisedAngular_bound u p ξ)
  have b : |angularTest j u p ξ|≤testWeight u p*dualEnergy u p ξ := by
    simpa only [angularTest,abs_mul,abs_of_nonneg wb] using mul_le_mul_of_nonneg_left comp wb
  obtain ⟨lp,l1⟩ := share_range u p
  have range : |2*share u p-1|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have t0 := abs_nonneg (angularTest j u p ξ)
  have bound := mul_le_mul_of_nonneg_right l1 t0
  rw [one_mul] at bound
  refine ⟨b,?_,?_⟩
  · simp only [angularFirst,abs_mul,abs_of_pos lp,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [b,bound]
  · have aux := mul_le_mul_of_nonneg_left range lp.le
    rw [mul_one] at aux
    have finish := mul_le_mul_of_nonneg_right (aux.trans l1) t0
    rw [one_mul] at finish
    simp only [angularSecond,abs_mul,abs_of_pos lp,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [b,finish]

theorem angular_material_jets (j : Bool) {u du : ℝ → ℝ} {z ddu : ℝ}
    (hz : HasDerivAt u (du z) z) (hzz : HasDerivAt du ddu z) (p ξ : C2) :
    HasDerivAt (fun s => angularTest j (u s) p ξ) (angularFirst j (u z) p ξ*du z) z ∧
    HasDerivAt (fun s => angularFirst j (u s) p ξ*du s)
      (angularSecond j (u z) p ξ*(du z)^2+angularFirst j (u z) p ξ*ddu) z := by
  refine ⟨(angularTest_deriv j _ _ _).1.comp z hz,?_⟩
  apply (((angularTest_deriv j _ _ _).2.comp z hz).mul hzz).congr_deriv
  dsimp; ring

theorem angular_material_heat_bound (j : Bool) {u uz uzz ut c L : ℝ} (hL : 0<L)
    (az : |uz|≤1/L) (azz : |uzz|≤1/L^2) (atime : |ut|≤1/L^2) (p ξ : C2) :
    |angularFirst j u p ξ*ut-c*(angularSecond j u p ξ*uz^2+angularFirst j u p ξ*uzz)|≤
      (2+6*|c|)*testWeight u p*dualEnergy u p ξ/L^2 := by
  obtain ⟨b,d,dd⟩ := angular_bounds j u p ξ
  let T := testWeight u p*dualEnergy u p ξ
  have ht : 0≤T := (abs_nonneg _).trans b
  have h2 : 0≤2*T := by positivity
  have h4 : 0≤4*T := by positivity
  have z2 := pow_le_pow_left₀ (abs_nonneg uz) az 2
  rw [sq_abs,div_pow,one_pow] at z2
  have term₁ := mul_le_mul d atime (abs_nonneg _) h2
  have term₂ := mul_le_mul d azz (abs_nonneg _) h2
  have term₃ := mul_le_mul dd z2 (sq_nonneg _) h4
  have both := abs_add_le (angularSecond j u p ξ*uz^2) (angularFirst j u p ξ*uzz)
  simp only [abs_mul,abs_of_nonneg (sq_nonneg uz)] at both
  have prod := mul_le_mul_of_nonneg_left (both.trans (add_le_add term₃ term₂)) (abs_nonneg c)
  have last := abs_sub (angularFirst j u p ξ*ut) (c*(angularSecond j u p ξ*uz^2+angularFirst j u p ξ*uzz))
  rw [abs_mul,abs_mul] at last
  exact last.trans ((add_le_add term₁ prod).trans_eq (by ring))

end Ricci5.Kummer.EHBolt
