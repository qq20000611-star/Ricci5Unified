import Ricci5.EguchiHansonClosedL2
import Ricci5.EguchiHansonEulerSupport
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The Euler parametrization covers every nonzero vector up to the
deck transformation. This includes the two axes of the Hopf map. -/
noncomputable section
open Set
namespace Ricci5.Kummer.FlatCone.Exterior
open Hopf Ricci5.EguchiHanson.PeriodForm

private theorem shift_phi (r t p q : ℝ) :
    polarLift (r,t,p+2*Real.pi,q)= -polarLift (r,t,p,q) := by
  have e : (q+(p+2*Real.pi))/2=(q+p)/2+Real.pi := by ring
  have d : (q-(p+2*Real.pi))/2=(q-p)/2-Real.pi := by ring
  ext i
  fin_cases i <;> simp [polarLift,e,d]

private theorem shift_psi (r t p q : ℝ) :
    polarLift (r,t,p,q+2*Real.pi)= -polarLift (r,t,p,q) := by
  have e : (q+2*Real.pi+p)/2=(q+p)/2+Real.pi := by ring
  have d : (q+2*Real.pi-p)/2=(q-p)/2+Real.pi := by ring
  ext i
  fin_cases i <;> simp [polarLift,e,d]

private theorem normalize_angle (f : ℝ → Source)
    (hf : ∀ t, f (t+2*Real.pi)= -f t)
    {t : ℝ} (ht : t∈Icc (-(2*Real.pi)) (2*Real.pi)) {x : Source}
    (h : f t=x ∨ f t= -x) : ∃ s∈Icc 0 (2*Real.pi), f s=x ∨ f s= -x := by
  by_cases h0 : 0≤t
  · exact ⟨t,⟨h0,ht.2⟩,h⟩
  refine ⟨t+2*Real.pi,⟨by linarith [ht.1],by linarith⟩,?_⟩
  rw [hf]
  rcases h with h|h
  · exact Or.inr (congrArg Neg.neg h)
  · exact Or.inl (by rw [h,neg_neg])

private theorem polar_pair {u v r : ℝ} (hu : 0≤u) (hv : 0≤v) (hr : 0<r)
    (e : u^2+v^2=r^2) :
    ∃ t ∈ Icc 0 Real.pi, r*Real.cos (t/2)=u ∧ r*Real.sin (t/2)=v := by
  have lo : 0≤u/r := by positivity
  have hi : u/r≤1 := (div_le_one hr).mpr (by nlinarith)
  refine ⟨2*Real.arccos (u/r),⟨by linarith [Real.arccos_nonneg (u/r)],
    by linarith [Real.arccos_le_pi_div_two.mpr lo]⟩,?_⟩
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),Real.cos_arccos (by linarith) hi,
    Real.sin_arccos]
  have sq : 1-(u/r)^2=(v/r)^2 := by field_simp; linarith
  rw [sq,Real.sqrt_sq (by positivity)]
  constructor <;> field_simp

theorem polarLift_covers (x : Source) {r R : ℝ} (hr : 0<r) (hR : R<r) (hx : mass x=r^2) :
    ∃ y∈fullBox R, y.1=r ∧ (polarLift y=x ∨ polarLift y= -x) := by
  let z : ℂ := ⟨x 0,x 1⟩
  let w : ℂ := ⟨x 2,x 3⟩
  have sq : ‖z‖^2+‖w‖^2=r^2 := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply]
    change x 0*x 0+x 1*x 1+(x 2*x 2+x 3*x 3)=r^2
    unfold mass at hx
    linarith
  obtain ⟨t,ht,u,v⟩ := polar_pair (norm_nonneg _) (norm_nonneg _) hr sq
  let p := z.arg-w.arg
  let q := z.arg+w.arg
  have ep : (q+p)/2=z.arg := by unfold p q; ring
  have eq : (q-p)/2=w.arg := by unfold p q; ring
  have rep : polarLift (r,t,p,q)=x := by
    ext i
    fin_cases i <;> simp [polarLift,ep,eq,←mul_assoc,u,v,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
    all_goals rfl
  have hp : p∈Icc (-(2*Real.pi)) (2*Real.pi) := by
    unfold p
    constructor <;> linarith [z.neg_pi_lt_arg,z.arg_le_pi,w.neg_pi_lt_arg,w.arg_le_pi]
  have hq : q∈Icc (-(2*Real.pi)) (2*Real.pi) := by
    unfold q
    constructor <;> linarith [z.neg_pi_lt_arg,z.arg_le_pi,w.neg_pi_lt_arg,w.arg_le_pi]
  obtain ⟨a,ha,ra⟩ := normalize_angle (fun s => polarLift (r,t,s,q)) (fun s => shift_phi r t s q) hp (Or.inl rep)
  obtain ⟨b,hb,rb⟩ := normalize_angle (fun s => polarLift (r,t,a,s)) (shift_psi r t a) hq ra
  exact ⟨(r,t,a,b),⟨hR,ht,ha,hb⟩,rfl,rb⟩

end Ricci5.Kummer.FlatCone.Exterior
