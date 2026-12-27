import Ricci5.EguchiHansonBoltForm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Two material derivatives of the normalized scale tensor in the
fixed smooth affine charts of O(-2). Estimates remain relative to the
decaying mode amplitude, including over the exceptional sphere. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric

def share (u : ℝ) (p : C2) := (Real.exp u)^2/((Real.exp u)^2+fibreSquare p)
def horizontalEnergy (u : ℝ) (p v : C2) :=
  momentum (Real.exp u) p/(CapMetric.weight p.1)^2*Complex.normSq v.1
def verticalEnergy (u : ℝ) (p v : C2) :=
  1/(4*momentum (Real.exp u) p)*Complex.normSq (vertical p v)
def normalizedScale (u : ℝ) (p v : C2) := Real.exp u*variation (Real.exp u) p v
private def slope (l : ℝ) := 2*l*(1-l)
private def accel (l : ℝ) := 2*slope l*(1-2*l)

def scaleFirst (u : ℝ) (p v : C2) :=
  let l := share u p
  let H := horizontalEnergy u p v
  let V := verticalEnergy u p v
  slope l*(H-V)+l^2*(H+V)

def scaleSecond (u : ℝ) (p v : C2) :=
  let l := share u p
  let H := horizontalEnergy u p v
  let V := verticalEnergy u p v
  (accel l+l^3)*(H-V)+3*l*slope l*(H+V)

theorem share_range (u : ℝ) (p : C2) : 0<share u p ∧ share u p≤1 := by
  have den := add_pos_of_pos_of_nonneg (sq_pos_of_pos (Real.exp_pos u)) (fibreSquare_nonneg p)
  exact ⟨div_pos (sq_pos_of_pos (Real.exp_pos u)) den,(div_le_one den).mpr (le_add_of_nonneg_right (fibreSquare_nonneg p))⟩

private theorem share_derivative (u : ℝ) (p : C2) : HasDerivAt (fun t => share t p) (slope (share u p)) u := by
  let b := fibreSquare p
  have den := (add_pos_of_pos_of_nonneg (sq_pos_of_pos (Real.exp_pos u)) (fibreSquare_nonneg p)).ne'
  have dt := (Real.hasDerivAt_exp u).pow 2
  apply (dt.div (dt.add_const b) den).congr_deriv
  dsimp [share,slope,b]
  field_simp [den]

private theorem momentum_log_derivative (u : ℝ) (p : C2) :
    HasDerivAt (fun t => momentum (Real.exp t) p) (share u p*momentum (Real.exp u) p) u := by
  have hp := (momentum_pos (Real.exp_pos u) p).ne'
  apply ((momentum_deriv (Real.exp_pos u) p).comp u (Real.hasDerivAt_exp u)).congr_deriv
  rw [share,←momentum_sq]
  field_simp [hp]

private theorem block_derivatives (u : ℝ) (p v : C2) :
    HasDerivAt (fun t => horizontalEnergy t p v) (share u p*horizontalEnergy u p v) u ∧
    HasDerivAt (fun t => verticalEnergy t p v) (-share u p*verticalEnergy u p v) u := by
  have dm := momentum_log_derivative u p
  have q := (momentum_pos (Real.exp_pos u) p).ne'
  constructor
  · apply ((dm.div_const ((CapMetric.weight p.1)^2)).mul_const (Complex.normSq v.1)).congr_deriv
    unfold horizontalEnergy; ring
  · have dn : 4*momentum (Real.exp u) p≠0 := mul_ne_zero (by norm_num) q
    apply (((hasDerivAt_const u (1:ℝ)).div (dm.const_mul 4) dn).mul_const
      (Complex.normSq (vertical p v))).congr_deriv
    dsimp [verticalEnergy]; field_simp [q]; ring

theorem normalizedScale_formula (u : ℝ) (p v : C2) :
    normalizedScale u p v=share u p*(horizontalEnergy u p v-verticalEnergy u p v) := by
  dsimp [normalizedScale,share,variation,variationRate,horizontalEnergy,verticalEnergy]; ring

theorem normalizedScale_derivative (u : ℝ) (p v : C2) :
    HasDerivAt (fun t => normalizedScale t p v) (scaleFirst u p v) u := by
  obtain ⟨dh,dv⟩ := block_derivatives u p v
  simp_rw [normalizedScale_formula]
  apply ((share_derivative u p).mul (dh.sub dv)).congr_deriv
  dsimp only [scaleFirst,Pi.sub_apply]; ring

theorem scaleFirst_derivative (u : ℝ) (p v : C2) :
    HasDerivAt (fun t => scaleFirst t p v) (scaleSecond u p v) u := by
  let l := fun t => share t p
  have dl := share_derivative u p
  obtain ⟨dh,dv⟩ := block_derivatives u p v
  have sl : HasDerivAt (fun t => slope (l t)) (accel (l u)) u := by
    apply ((dl.const_mul 2).mul (dl.const_sub 1)).congr_deriv
    dsimp [slope,accel,l]; ring
  apply ((sl.mul (dh.sub dv)).add ((dl.pow 2).mul (dh.add dv))).congr_deriv
  dsimp only [scaleSecond,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,l]; ring

theorem scale_derivative_bounds (u : ℝ) (p v : C2) :
    |normalizedScale u p v|≤share u p*metricSquare (Real.exp u) p v ∧
    |scaleFirst u p v|≤3*share u p*metricSquare (Real.exp u) p v ∧
    |scaleSecond u p v|≤11*share u p*metricSquare (Real.exp u) p v := by
  let l := share u p
  let H := horizontalEnergy u p v
  let V := verticalEnergy u p v
  let E := H+V
  have ⟨lp,l1⟩ := share_range u p
  have l0 : 0≤l := lp.le
  change l≤1 at l1
  have q := momentum_pos (Real.exp_pos u) p
  have hn : 0≤H := mul_nonneg (div_nonneg q.le (sq_nonneg _)) (Complex.normSq_nonneg _)
  have vn : 0≤V := mul_nonneg (div_nonneg zero_le_one (mul_nonneg (by norm_num) q.le)) (Complex.normSq_nonneg _)
  have en : 0≤E := add_nonneg hn vn
  have diff : |H-V|≤E := abs_le.mpr ⟨by dsimp [E]; linarith,by dsimp [E]; linarith⟩
  have sl0 : 0≤slope l := mul_nonneg (mul_nonneg (by norm_num) l0) (sub_nonneg.mpr l1)
  have sl2 : slope l≤2*l := mul_le_of_le_one_right (mul_nonneg (by norm_num) l0) (by linarith)
  have ac : |accel l|≤4*l := by
    rw [accel,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) sl0)]
    have bounds : |1-2*l|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have up := mul_le_of_le_one_right (mul_nonneg (by norm_num : (0:ℝ)≤2) sl0) bounds
    linarith
  have power2 : l^2≤l := by simpa only [pow_two] using mul_le_of_le_one_right l0 l1
  have power3 : l^3≤l := (pow_le_pow_of_le_one l0 l1 (by decide : 2≤3)).trans power2
  have first : |slope l*(H-V)+l^2*E|≤(2*l+l)*E := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg sl0,abs_of_nonneg (mul_nonneg (sq_nonneg l) en),add_mul]
    exact add_le_add (mul_le_mul sl2 diff (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right power2 en)
  have second : |(accel l+l^3)*(H-V)+3*l*slope l*E|≤(5*l+6*l)*E := by
    have cs : |accel l+l^3|≤5*l :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg (pow_nonneg l0 3)]; linarith only [ac,power3])
    have mix : 3*l*slope l≤6*l := by
      have mult := mul_le_mul_of_nonneg_left sl2 (mul_nonneg (by norm_num : (0:ℝ)≤3) l0)
      nlinarith only [mult,power2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) l0) sl0) en),add_mul]
    exact add_le_add (mul_le_mul cs diff (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right mix en)
  rw [normalizedScale_formula]
  change |l*(H-V)|≤l*E ∧ |slope l*(H-V)+l^2*E|≤3*l*E ∧
    |(accel l+l^3)*(H-V)+3*l*slope l*E|≤11*l*E
  rw [abs_mul,abs_of_nonneg l0]
  exact ⟨mul_le_mul_of_nonneg_left diff l0,by linarith only [first],by linarith only [second]⟩

theorem axial_second {u du : ℝ → ℝ} {z ddu : ℝ} (hz : HasDerivAt u (du z) z)
    (hzz : HasDerivAt du ddu z) (p v : C2) :
    HasDerivAt (fun s => normalizedScale (u s) p v) (scaleFirst (u z) p v*du z) z ∧
    HasDerivAt (fun s => scaleFirst (u s) p v*du s)
      (scaleSecond (u z) p v*(du z)^2+scaleFirst (u z) p v*ddu) z := by
  refine ⟨(normalizedScale_derivative (u z) p v).comp z hz,?_⟩
  apply (((scaleFirst_derivative (u z) p v).comp z hz).mul hzz).congr_deriv
  dsimp; ring

end Ricci5.Kummer.EHBolt
