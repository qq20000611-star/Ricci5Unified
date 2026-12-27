import Ricci5.KummerA5GaussianJet

/-! # Rapid axial decay at every fixed positive physical lag -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def axisPoint (b x : ℝ) : AxisHeat.Y := (1,(x/b) • e 0)

variable {p : Params} {b h : ℝ}

theorem axis_value (d : 0 < b) (q : b^2 = p.a*h) (x : ℝ) :
    K (axisPoint b x) = edgeMass * Real.sqrt (4*Real.pi*(p.a*h)) * gaussian p.a h x := by
  have t : 0 < p.a*h := q ▸ sq_pos_of_pos d
  have a : cut 1 = edgeMass := by
    rw [cut,primitive_all (by norm_num : (3:ℝ) ≤ 4*1),primitive_off le_rfl,sub_zero]
  simp only [axisPoint,K,heat_apply,a,power,Real.one_rpow,mul_one,
    AxisHeat.gaussian,argument,norm_smul,norm_e,Real.norm_eq_abs,sq_abs,div_pow,q,gaussian]
  rw [show -(x^2/(p.a*h)/4) = -x^2/(4*(p.a*h)) by ring]
  rw [mul_assoc edgeMass, mul_div_cancel₀ _ (show Real.sqrt (4*Real.pi*(p.a*h)) ≠ 0 by
    have := p.speed
    have := pos_of_mul_pos_right t p.speed.le
    positivity)]

theorem axis_derivative (d : 0 < b) (q : b^2 = p.a*h) (x : ℝ) (j : ℕ) :
    jet K (sp j) (axisPoint b x) = b^j*(edgeMass * Real.sqrt (4*Real.pi*(p.a*h))) *
      iteratedDeriv j (gaussian p.a h) x := by
  have v := p.speed
  have r : 0 < h := pos_of_mul_pos_right (q ▸ sq_pos_of_pos d : 0 < p.a*h) v.le
  have w : b^2/p.a*(axisPoint b x).1 = h := by rw [q]; change p.a*h/p.a*1=h; field_simp
  have y : b * coord (axisPoint b x).2 0 = x := by
    simp only [axisPoint,coord_one,mul_div_cancel₀ _ d.ne']
  rw [axial_gaussian p d,w,y,axis_value d q,ratio]
  field_simp [(gaussian_pos p r x).ne']

theorem axis_size (d : 0 < b) (x : ℝ) :
    1+|x| ≤ (1+b) * size (axisPoint b x) := by
  have l := size_space (axisPoint b x)
  simp only [axisPoint,norm_smul,norm_e,mul_one,Real.norm_eq_abs,abs_div,abs_of_pos d] at l
  rw [add_mul,one_mul,mul_comm b]
  exact add_le_add (size_one _) ((div_le_iff₀ d).mp l)

theorem gaussian_decay (p : Params) (d : 0 < h) (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDeriv j (gaussian p.a h) x| * (1+|x|)^n ≤ C := by
  let b := Real.sqrt (p.a*h)
  have q : 0 < b := Real.sqrt_pos_of_pos (mul_pos p.speed d)
  let A := b^j * (edgeMass * Real.sqrt (4*Real.pi*(p.a*h)))
  have t := p.speed
  have m := edgeMass_pos
  have v : 0 < A := by unfold A; positivity
  obtain ⟨C,s,l⟩ := (bandK.all (sp j)).rapid n
  have c := zero_le_one.trans s
  refine ⟨C*(1+b)^n/A,by positivity,?_⟩
  intro x
  have w := l (axisPoint b x)
  rw [axis_derivative q (Real.sq_sqrt (mul_pos t d).le),abs_mul,abs_of_pos v] at w
  rw [le_div_iff₀ v]
  calc
    _ ≤ |iteratedDeriv j (gaussian p.a h) x| * ((1+b)*size (axisPoint b x))^n * A := by
      have := axis_size q x; gcongr
    _ = A * |iteratedDeriv j (gaussian p.a h) x| * size (axisPoint b x)^n * (1+b)^n := by
      rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right w (by positivity)

end Ricci5.Kummer.Terminal
