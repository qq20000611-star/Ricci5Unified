import Ricci5.KummerRoundCriterion
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

variable [flatShapeData : Ricci5.Kummer.FlatShape]

noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-! Finite angular support, allowing arbitrary polar amplitudes. -/
inductive AngularPoly : (Angle → ℝ) → Prop where
  | wave (a : ℝ → ℝ) (m n : ℤ) (d : ℝ) :
      AngularPoly (fun z => a z.1 * waveCos m n d z.2)
  | add {f g} : AngularPoly f → AngularPoly g → AngularPoly (fun z => f z + g z)

theorem AngularPoly.polarPart (a : ℝ → ℝ) : AngularPoly (fun z => a z.1) := by
  simpa [waveCos,ang] using AngularPoly.wave a 0 0 0

theorem AngularPoly.mul {f g : Angle → ℝ} (h : AngularPoly f) (k : AngularPoly g) :
    AngularPoly (fun z => f z * g z) := by
  induction h with
  | add _ _ i j => simp only [add_mul]; exact i.add j
  | wave a m n d =>
    induction k with
    | add _ _ i j => simp only [mul_add]; exact i.add j
    | wave b p q e =>
      let c := fun x => a x*b x/2
      convert (AngularPoly.wave c (m-p) (n-q) (d-e)).add
        (AngularPoly.wave c (m+p) (n+q) (d+e)) using 1
      funext z
      have h := two_mul_cos_mul_cos (ang m n d z.2) (ang p q e z.2)
      have sub : ang (m-p) (n-q) (d-e) z.2 = ang m n d z.2 - ang p q e z.2 := by
        unfold ang; push_cast; ring
      have add : ang (m+p) (n+q) (d+e) z.2 = ang m n d z.2 + ang p q e z.2 := by
        unfold ang; push_cast; ring
      unfold waveCos c
      rw [sub,add]
      linear_combination (a z.1*b z.1/2)*h

def cylinderMap (z : box) : Fin 5 → ℝ :=
  ![z.val.1,cos z.val.2.1,sin z.val.2.1,cos z.val.2.2,sin z.val.2.2]

abbrev Cylinder := ↥(Set.range cylinderMap)

def wrapBox : C(↥box,Cylinder) where
  toFun z := ⟨cylinderMap z,z,rfl⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp [cylinderMap] <;> fun_prop

theorem wrapBox_surj : Function.Surjective wrapBox := by
  rintro ⟨_,z,rfl⟩
  exact ⟨z,rfl⟩

def angularAlgebra : Subalgebra ℝ C(Cylinder,ℝ) where
  carrier := {f | ∃ p, AngularPoly p ∧ ∀ z : box, f (wrapBox z) = p z.val}
  add_mem' := by
    rintro f g ⟨p,h,e⟩ ⟨q,k,d⟩
    exact ⟨_,h.add k,fun z => congrArg₂ (· + ·) (e z) (d z)⟩
  mul_mem' := by
    rintro f g ⟨p,h,e⟩ ⟨q,k,d⟩
    exact ⟨_,h.mul k,fun z => congrArg₂ (· * ·) (e z) (d z)⟩
  zero_mem' := ⟨_,AngularPoly.polarPart (fun _ => 0),fun _ => rfl⟩
  one_mem' := ⟨_,AngularPoly.polarPart (fun _ => 1),fun _ => rfl⟩
  algebraMap_mem' r := ⟨_,AngularPoly.polarPart (fun _ => r),fun _ => by simp⟩

theorem angular_separates : angularAlgebra.SeparatesPoints := by
  intro x y h
  obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ y.val i := by
    by_contra! e
    exact h (Subtype.ext (funext e))
  let f : C(Cylinder,ℝ) := ⟨fun z => z.val i,(continuous_apply i).comp continuous_subtype_val⟩
  refine ⟨_,⟨f,?_,rfl⟩,hi⟩
  change ∃ p, AngularPoly p ∧ ∀ z : box, cylinderMap z i = p z.val
  fin_cases i
  · exact ⟨_,AngularPoly.polarPart id,fun _ => rfl⟩
  · refine ⟨_,AngularPoly.wave (fun _ => 1) 1 0 0,?_⟩
    intro z; simp [cylinderMap,waveCos,ang]
  · refine ⟨_,AngularPoly.wave (fun _ => 1) 1 0 (-(π/2)),?_⟩
    intro z; simp [cylinderMap,waveCos,ang,←sub_eq_add_neg,cos_sub]
  · refine ⟨_,AngularPoly.wave (fun _ => 1) 0 1 0,?_⟩
    intro z; simp [cylinderMap,waveCos,ang]
  · refine ⟨_,AngularPoly.wave (fun _ => 1) 0 1 (-(π/2)),?_⟩
    intro z; simp [cylinderMap,waveCos,ang,←sub_eq_add_neg,cos_sub]

end Ricci5.EguchiHanson.Link.Mode
