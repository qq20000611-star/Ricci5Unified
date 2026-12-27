import Ricci5.EguchiHansonQuaternionRows
import Ricci5.EguchiHansonHodgeResidual

/-! Exact radial scaling for a compactified period pair. The small
radial coefficient at the bolt compensates the speed of the chart. -/
noncomputable section
open Set Matrix
open scoped Quaternion
namespace Ricci5.EguchiHanson.Link
open PeriodForm

def halfProduct (a s : ℝ) := speed a s*radial a s/2
def rootProfile (a s : ℝ) := Real.sqrt (profile a (radial a s))

theorem scale {a s : ℝ} (ha : 0<a) (hs : s∈Ioo (0:ℝ) 1) :
    0<halfProduct a s ∧ 0<rootProfile a s ∧ rootProfile a s≤1 ∧
    rootProfile a s*radial a s^2≤2*halfProduct a s := by
  have pp := hs.1
  have hz : 0<1-s^2 := by nlinarith [hs.2]
  have r := radial_gt ha hs
  have rp := ha.trans r
  have hp := profile_pos ha r
  have ps : 0<speed a s := by unfold speed; positivity
  have pos : 0<rootProfile a s := Real.sqrt_pos.mpr hp
  have sq : rootProfile a s^2=1-(1-s^2)^8 := by
    rw [rootProfile,Real.sq_sqrt hp.le,profile,radial]
    field_simp
  have lo : rootProfile a s≤4*s := by
    have b := one_add_mul_le_pow (by linarith : -2≤ -(s^2)) 8
    norm_num only [Nat.cast_ofNat,←sub_eq_add_neg] at b
    nlinarith only [sq,b,pp,sq_nonneg s]
  have vs : 4*s*radial a s=speed a s*(1-s^2) := by
    unfold radial speed
    field_simp
  have e : rootProfile a s*radial a s≤speed a s := by
    apply (mul_le_mul_of_nonneg_right lo rp.le).trans
    rw [vs]
    exact mul_le_of_le_one_right ps.le (by linarith [sq_nonneg s])
  unfold halfProduct
  refine ⟨by positivity,pos,by nlinarith only [sq,show 0≤(1-s^2)^8 by positivity],?_⟩
  linarith only [mul_le_mul_of_nonneg_right e rp.le]

theorem weight_eval {a : ℝ} {x : ℝ × Angle} (ha : 0<a) (m : x∈inside) :
    let r := radial a x.1
    let S := rootProfile a x.1
    let w := weights a (point a x.1 x.2)
    Real.sqrt (w 0)=S⁻¹ ∧ Real.sqrt (w 1)=r/2 ∧
    Real.sqrt (w 2)=r/2*Real.sin x.2.1 ∧ Real.sqrt (w 3)=r/2*S := by
  let r := radial a x.1
  have rp : 0<r := ha.trans (radial_gt ha m.1)
  have p : 0<angular r := by unfold angular; positivity
  have h : Real.sqrt (angular r)=r/2 := by
    rw [show angular r=(r/2)^2 by unfold angular; ring,Real.sqrt_sq (by positivity)]
  have ht := Real.sin_pos_of_mem_Ioo m.2.1
  dsimp only
  exact ⟨Real.sqrt_inv _,h,by
    change Real.sqrt (angular r*Real.sin x.2.1^2)=_
    rw [Real.sqrt_mul p.le,h,Real.sqrt_sq ht.le],by
    change Real.sqrt (angular r*profile a r)=_
    rw [Real.sqrt_mul p.le,h]; rfl⟩

set_option maxHeartbeats 750000 in
theorem radial_quaternion {a : ℝ} {x : ℝ × Angle} (ha : 0<a) (m : x∈inside)
    {q : ℍ} (hq : q.re=0) :
    let w := rpull (speed a x.1) (quaternionForm a (point a x.1 x.2) q)
    let S := rootProfile a x.1
    let L := halfProduct a x.1
    L*q.imI= -(S*w 0) ∧
    (L*q.imJ)*Real.sin x.2.1=S*(w 1-Real.cos x.2.1*w 2) ∧ L*q.imK=w 2 := by
  have sp := (scale ha m.1).2.1
  obtain ⟨h0,h1,h2,h3⟩ := weight_eval ha m
  dsimp only
  rw [quaternionForm_eq _ _ hq]
  simp (config:={decide:=true}) [rpull,summand,wedge,orthCoframe,coframe,transvection,
    Matrix.single,h0,h1,h2,h3,halfProduct,show point a x.1 x.2 1=x.2.1 from rfl]
  <;> field_simp
  <;> norm_num <;> ring
  all_goals simp

end Ricci5.EguchiHanson.Link
