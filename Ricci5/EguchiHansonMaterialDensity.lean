import Ricci5.EguchiHansonMovingScaleMode
import Ricci5.EguchiHansonDualNorm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The uncut scale-mode test after raising both indices and multiplying
by a⁻⁴. The affine volume determinant is constant. The material heat
commutator is estimated on arbitrary moving log-area paths, through the bolt. -/
noncomputable section
open Set Filter Function Topology
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric

private def exchange (p ξ : C2) : C2 :=
  (2*(CapMetric.weight p.1:ℂ)*ξ.2,2*(ξ.1-coefficient p*ξ.2))

private theorem vertical_exchange (p ξ : C2) :
    vertical p (exchange p ξ)=2*(CapMetric.weight p.1:ℂ)*ξ.1 := by
  unfold vertical exchange; dsimp; ring

def dualH (u : ℝ) (p ξ : C2) := (CapMetric.weight p.1)^2/momentum (Real.exp u) p*Complex.normSq ξ.1
def dualV (u : ℝ) (p ξ : C2) := 4*momentum (Real.exp u) p*Complex.normSq ξ.2
def dualEnergy (u : ℝ) (p ξ : C2) := dualH u p ξ+dualV u p ξ

theorem dual_blocks (u : ℝ) (p ξ : C2) :
    horizontalEnergy u p (exchange p ξ)=dualV u p ξ ∧
    verticalEnergy u p (exchange p ξ)=dualH u p ξ := by
  have hw := (CapMetric.weight_pos p.1).ne'
  have hq := (momentum_pos (Real.exp_pos u) p).ne'
  constructor
  · unfold horizontalEnergy dualV exchange
    simp only [Complex.normSq_mul,Complex.normSq_ofReal]
    norm_num
    field_simp [hw] <;> ring
  · unfold verticalEnergy dualH
    rw [vertical_exchange]
    simp only [Complex.normSq_mul,Complex.normSq_ofReal]
    norm_num
    field_simp [hq] <;> ring

theorem actual_dual_energy {u a : ℝ} (scale : Real.exp u=a^2) (p ξ : C2) :
    dualEnergy u p ξ=EHMaximum.dualSquare a p ξ := by
  rw [dualEnergy,dualH,dualV,scale]
  have q : momentum (a^2) p=EHMaximum.Q a p := by unfold momentum EHMaximum.Q; congr 2; ring
  rw [q]; rfl

private def pref (u : ℝ) := Real.exp (-2*u)
def scaleTest (u : ℝ) (p ξ : C2) := pref u*share u p*(dualH u p ξ-dualV u p ξ)
def testFirst (u : ℝ) (p ξ : C2) :=
  -pref u*(scaleFirst u p (exchange p ξ)-2*normalizedScale u p (exchange p ξ))
def testSecond (u : ℝ) (p ξ : C2) :=
  -pref u*(scaleSecond u p (exchange p ξ)-4*scaleFirst u p (exchange p ξ)+4*normalizedScale u p (exchange p ξ))
def testWeight (u : ℝ) (p : C2) := 1/((Real.exp u)^2+fibreSquare p)

private theorem pref_deriv (u : ℝ) : HasDerivAt pref (-2*pref u) u := by
  apply (((hasDerivAt_id u).const_mul (-2)).exp).congr_deriv
  dsimp [pref]; ring

private theorem scaleTest_eq (u : ℝ) (p ξ : C2) :
    scaleTest u p ξ= -pref u*normalizedScale u p (exchange p ξ) := by
  obtain ⟨h,v⟩ := dual_blocks u p ξ
  rw [scaleTest,normalizedScale_formula,h,v]; ring

theorem scaleTest_deriv (u : ℝ) (p ξ : C2) :
    HasDerivAt (fun t => scaleTest t p ξ) (testFirst u p ξ) u ∧
    HasDerivAt (fun t => testFirst t p ξ) (testSecond u p ξ) u := by
  let w := exchange p ξ
  have hp := pref_deriv u
  have h := normalizedScale_derivative u p w
  have d := scaleFirst_derivative u p w
  constructor
  · simp_rw [scaleTest_eq]
    apply (hp.neg.mul h).congr_deriv; dsimp [testFirst,w]; ring
  · apply (hp.neg.mul (d.sub (h.const_mul 2))).congr_deriv
    dsimp [testSecond,w]; ring

theorem testWeight_identity (u : ℝ) (p : C2) : pref u*share u p=testWeight u p := by
  have e : Real.exp (-2*u)=((Real.exp u)^2)⁻¹ := by
    rw [show -2*u= -(u+u) by ring,Real.exp_neg,Real.exp_add,pow_two]
  unfold pref share testWeight; rw [e]
  field_simp [(Real.exp_pos u).ne']

theorem testWeight_radial {u a r : ℝ} (scale : Real.exp u=a^2) (p : C2)
    (radial : r^4=a^4+fibreSquare p) : testWeight u p=1/r^4 := by
  unfold testWeight; rw [scale,radial]; ring

theorem scaleTest_bounds (u : ℝ) (p ξ : C2) :
    |scaleTest u p ξ|≤testWeight u p*dualEnergy u p ξ ∧
    |testFirst u p ξ|≤5*testWeight u p*dualEnergy u p ξ ∧
    |testSecond u p ξ|≤27*testWeight u p*dualEnergy u p ξ := by
  let w := exchange p ξ
  have ⟨h,v⟩ := dual_blocks u p ξ
  have en : metricSquare (Real.exp u) p w=dualEnergy u p ξ := by
    change horizontalEnergy u p w+verticalEnergy u p w=_
    rw [h,v,dualEnergy,add_comm]
  obtain ⟨z,d,dd⟩ := scale_derivative_bounds u p w
  rw [en] at z d dd
  let A := share u p*dualEnergy u p ξ
  change |normalizedScale u p w|≤A at z
  have d' : |scaleFirst u p w|≤3*A := by dsimp only [A]; linarith only [d]
  have dd' : |scaleSecond u p w|≤11*A := by dsimp only [A]; linarith only [dd]
  have b1 := abs_sub (scaleFirst u p w) (2*normalizedScale u p w)
  have b2 := abs_add_le (scaleSecond u p w-4*scaleFirst u p w) (4*normalizedScale u p w)
  have b3 := abs_sub (scaleSecond u p w) (4*scaleFirst u p w)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at b1
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at b2 b3
  have one : |scaleFirst u p w-2*normalizedScale u p w|≤5*A := by linarith only [b1,z,d']
  have two : |scaleSecond u p w-4*scaleFirst u p w+4*normalizedScale u p w|≤27*A := by linarith only [b2,b3,z,d',dd']
  have pp : 0≤pref u := (Real.exp_pos _).le
  simp only [scaleTest_eq,testFirst,testSecond,abs_mul,abs_neg,abs_of_nonneg pp,←testWeight_identity]
  exact ⟨(mul_le_mul_of_nonneg_left z pp).trans_eq (by dsimp only [A]; ring),
    (mul_le_mul_of_nonneg_left one pp).trans_eq (by dsimp only [A]; ring),
    (mul_le_mul_of_nonneg_left two pp).trans_eq (by dsimp only [A]; ring)⟩

theorem material_test_jets {u du : ℝ → ℝ} {z ddu : ℝ} (hz : HasDerivAt u (du z) z)
    (hzz : HasDerivAt du ddu z) (p ξ : C2) :
    HasDerivAt (fun s => scaleTest (u s) p ξ) (testFirst (u z) p ξ*du z) z ∧
    HasDerivAt (fun s => testFirst (u s) p ξ*du s)
      (testSecond (u z) p ξ*(du z)^2+testFirst (u z) p ξ*ddu) z := by
  refine ⟨((scaleTest_deriv _ _ _).1.comp z hz),?_⟩
  apply ((((scaleTest_deriv _ _ _).2.comp z hz).mul hzz)).congr_deriv
  dsimp; ring

theorem material_heat_bound {u uz uzz ut c L : ℝ} (hl : 0<L) (az : |uz|≤1/L)
    (azz : |uzz|≤1/L^2) (atime : |ut|≤1/L^2) (p ξ : C2) :
    |testFirst u p ξ*ut-c*(testSecond u p ξ*uz^2+testFirst u p ξ*uzz)|≤
      (5+32*|c|)*testWeight u p*dualEnergy u p ξ/L^2 := by
  obtain ⟨_,d,dd⟩ := scaleTest_bounds u p ξ
  let T := testWeight u p*dualEnergy u p ξ
  have ht : 0≤T := (abs_nonneg _).trans (scaleTest_bounds u p ξ).1
  have b1 := mul_le_mul d atime (abs_nonneg _) (show 0≤5*testWeight u p*dualEnergy u p ξ by dsimp only [T] at ht; linarith only [ht])
  have b2 := mul_le_mul d azz (abs_nonneg _) (show 0≤5*testWeight u p*dualEnergy u p ξ by dsimp only [T] at ht; linarith only [ht])
  have z2 := pow_le_pow_left₀ (abs_nonneg uz) az 2
  rw [sq_abs,div_pow,one_pow] at z2
  have b3 := mul_le_mul dd z2 (sq_nonneg uz) (show 0≤27*testWeight u p*dualEnergy u p ξ by dsimp only [T] at ht; linarith only [ht])
  have b4 := abs_add_le (testSecond u p ξ*uz^2) (testFirst u p ξ*uzz)
  simp only [abs_mul,abs_of_nonneg (sq_nonneg uz)] at b4
  have b5 := mul_le_mul_of_nonneg_left (b4.trans (add_le_add b3 b2)) (abs_nonneg c)
  have b6 := abs_sub (testFirst u p ξ*ut) (c*(testSecond u p ξ*uz^2+testFirst u p ξ*uzz))
  rw [abs_mul,abs_mul] at b6
  exact b6.trans ((add_le_add b1 b5).trans_eq (by ring))

end Ricci5.Kummer.EHBolt
