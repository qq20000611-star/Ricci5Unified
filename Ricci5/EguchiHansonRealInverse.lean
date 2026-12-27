import Ricci5.EguchiHansonKahlerRates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! An explicit cometric, obtained by resolving a vector in the horizontal
complex line and the vertical complex line in the affine chart. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.Kummer.EHMaximum.RealChart
open CanonicalForm CapMetric LocalMetric
local notation "D" => LocalMetric.partialDeriv
local notation "Γ" => LocalMetric.christoffel
variable {a : ℝ}

def horWeight (a : ℝ) (p : C2) := (CapMetric.weight p.1)^2/Q a p
def vertWeight (a : ℝ) (p : C2) := (4*Q a p)/(CapMetric.weight p.1)^2

def proj (v : C2) : Mat := vecMulVec (coord v) (coord v)

def plane (v : C2) : Mat := proj v + proj (Complex.I • v)

def cometric (a : ℝ) (p : C2) :=
  horWeight a p • plane (horizontal p) + vertWeight a p • plane alongFibre

theorem proj_apply (v : C2) (x : R) : proj v *ᵥ x = (coord v ⬝ᵥ x) • coord v := by
  funext i
  simp only [proj,Matrix.mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem complex_act (z : ℂ) (v : C2) :
    z.re • v + z.im • (Complex.I • v) = z • v := by
  rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]

theorem plane_apply (a : ℝ) (p v u : C2) :
    plane v *ᵥ (gram a (coord p) *ᵥ coord u) =
      coord (((frame a p).pair v u) • v) := by
  rw [plane,Matrix.add_mulVec,proj_apply,proj_apply,gram_value,gram_value]
  simp only [ContinuousLinearEquiv.symm_apply_apply,rotated_pair]
  rw [← map_smul,← map_smul,← map_add]
  exact congrArg coord (complex_act _ _)

theorem hor_identity (ha : 0<a) (p u : C2) :
    (horWeight a p : ℂ)*(frame a p).pair (horizontal p) u=u.1 := by
  change _*(((Q a p/(CapMetric.weight p.1)^2:ℝ):ℂ)*star (horizontal p).1*u.1+
    _*star (vertical p (horizontal p))*vertical p u)=_
  rw [vertical_horizontal]
  simp only [horWeight,horizontal,star_one,star_zero,mul_zero,zero_mul,add_zero,
    mul_one,← mul_assoc,← Complex.ofReal_mul]
  have : (CapMetric.weight p.1)^2 / Q a p * (Q a p/(CapMetric.weight p.1)^2) = 1 := by
    field_simp [(Q_pos ha p).ne',(weight_pos p.1).ne']
  rw [this,Complex.ofReal_one,one_mul]

theorem vert_identity (ha : 0<a) (p u : C2) :
    (vertWeight a p : ℂ)*(frame a p).pair alongFibre u =
      vertical p u/(CapMetric.weight p.1:ℂ) := by
  change _*(((Q a p/(CapMetric.weight p.1)^2:ℝ):ℂ)*star alongFibre.1*u.1+
    ((1/(4*Q a p):ℝ):ℂ)*star (vertical p alongFibre)*vertical p u)=_
  rw [vertical_fibre]
  simp only [alongFibre,star_zero,mul_zero,zero_mul,zero_add,
    Complex.star_def,Complex.conj_ofReal,vertWeight,← mul_assoc,← Complex.ofReal_mul]
  have : 4*Q a p/(CapMetric.weight p.1)^2*(1/(4*Q a p))*CapMetric.weight p.1 =
      (CapMetric.weight p.1)⁻¹ := by
    field_simp [(Q_pos ha p).ne',(weight_pos p.1).ne']
  rw [this,Complex.ofReal_inv,div_eq_inv_mul]

theorem reconstruct (ha : 0<a) (p u : C2) :
    horWeight a p • ((frame a p).pair (horizontal p) u • horizontal p) +
      vertWeight a p • ((frame a p).pair alongFibre u • alongFibre) = u := by
  rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,smul_smul,hor_identity ha,vert_identity ha]
  apply Prod.ext
  · simp [horizontal,alongFibre]
  · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,alongFibre,horizontal,vertical]
    have hw : (CapMetric.weight p.1 : ℂ)≠0 := by exact_mod_cast (weight_pos _).ne'
    field_simp [hw]
    ring

theorem inverse_gram (ha : 0<a) (p : C2) : (gram a (coord p))⁻¹=cometric a p := by
  apply Matrix.inv_eq_left_inv
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec]
  suffices h : ∀ u, cometric a p *ᵥ (gram a (coord p) *ᵥ coord u) = coord u by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using! h (coord.symm (ax i))
  intro u
  rw [cometric,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    plane_apply,plane_apply,← map_smul,← map_smul,← map_add,reconstruct ha]

end Ricci5.Kummer.EHMaximum.RealChart
