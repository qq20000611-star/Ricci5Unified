import Ricci5.EguchiHansonLocalGram

/-! A relative modulus for the three geometric tests and the
Jacobian gives a modulus for the matrix of physical moments. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}
open scoped ENNReal
open Ricci5.CapMoments Ricci5.PeriodMoments
open scoped Matrix.Norms.Operator
namespace ShellTests
variable {h1 : (0:ℝ)<1}


theorem triple_bound (r ε x y : ℝ) (A B U V : Columns) (hr : 0≤r) (he : 0≤ε)
    (hy : |y|≤2) (hx : |x-y|≤ε)
    (a : ‖A‖≤2*r) (b : ‖B‖≤2*r) (u : ‖U‖≤2*r)
    (du : ‖A-U‖≤ε*r) (dv : ‖B-V‖≤ε*r) :
    |x*⟪A,B⟫-y*⟪U,V⟫|≤12*ε*r^2 := by
  have q := (abs_real_inner_le_norm A B).trans (mul_le_mul a b (norm_nonneg _) (by positivity))
  have k : |⟪A,B⟫-⟪U,V⟫|≤(ε*r)*(2*r)+(2*r)*(ε*r) := by
    have e : ⟪A,B⟫-⟪U,V⟫=⟪A-U,B⟫+⟪U,B-V⟫ := by rw [inner_sub_left,inner_sub_right]; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul du b (norm_nonneg _) (by positivity)))
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul u dv (norm_nonneg _) (by positivity))))
  rw [show x*⟪A,B⟫-y*⟪U,V⟫=(x-y)*⟪A,B⟫+y*(⟪A,B⟫-⟪U,V⟫) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hx q (abs_nonneg _) he)
    (mul_le_mul hy k (abs_nonneg _) (by norm_num))).trans_eq (by ring)

namespace Data

structure Close (p q : Data h1) (ε : ℝ) : Prop where
  nn : 0≤ε
  jac : ∀ᵐ x ∂chartVol h1, x∈annulus → |p.J x-q.J x|≤ε
  modes : ∀ i, ∀ᵐ x ∂chartVol h1, x∈annulus →
    ‖p.Z i x-q.Z i x‖≤ε*profileNorm x

variable {p q : Data h1} {ε : ℝ}

theorem Close.entry_bound (h : Close p q ε) (i j) :
    ∀ᵐ x ∂chartVol h1, ‖p.entry i j x-q.entry i j x‖≤(12*ε)*referenceEnergy h1 x := by
  filter_upwards [q.jac,h.jac,p.modes i,p.modes j,q.modes i,h.modes i,h.modes j]
    with x e f a b u d k
  by_cases m : x∈annulus
  · have v := (bump_range h1 x).1
    rw [entry,entry,←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg v]
    apply (mul_le_mul_of_nonneg_left (triple_bound _ _ _ _ _ _ _ _ (profile_nn x)
      h.nn (e m) (f m) (a m) (b m) (u m) (d m) (k m)) v).trans_eq
    unfold referenceEnergy
    ring
  · simp [entry,referenceEnergy,bump_zero h1 m]

theorem Close.gram_bound (h : Close p q ε) :
    ‖p.gram-q.gram‖≤36*ε*mass h1 := by
  have e := h.nn
  have u := mass_pos h1
  rw [show 36*ε*mass h1=3*(12*ε*mass h1) by ring]
  apply norm_le_three_of_entries (by positivity)
  intro i j
  change |(∫ x,p.entry i j x ∂chartVol h1)-(∫ x,q.entry i j x ∂chartVol h1)|≤_
  rw [←integral_sub (p.integrable i j) (q.integrable i j),←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((energy_integrable h1).const_mul (12*ε))
    (h.entry_bound i j)).trans_eq ?_
  rw [integral_const_mul,energy_mass]

end Data

end ShellTests

end Ricci5.EguchiHanson.Link
