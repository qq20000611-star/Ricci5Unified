import Ricci5.KummerFourierData

variable [flatShapeData : Ricci5.Kummer.FlatShape]

noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-! Construct the genuine finite-energy wave at any prescribed frequency and phase. -/
theorem coeff_sq (w : Wave) (r : Bool) {f : Tor → ℝ} (hf : ContinuousOn f square) :
    weight w * coeff w r f ^ 2 ≤ ∫ y in square, f y ^ 2 := by
  let a := coeff w r f
  let g := fun y => a * trig w r y
  have h₁ : (∫ y in square, g y * g y) = weight w * a^2 := by
    simp only [g,show ∀ z : ℝ, a*z*(a*z) = a^2*(z*z) from fun z => by ring,
      integral_const_mul,trig_diag,mul_comm]
  have h₂ : (∫ y in square, g y * f y) = weight w * a^2 := by
    simp only [g,mul_assoc,integral_const_mul]
    have hp := weight_pos w
    unfold a coeff
    field_simp
  have le := square_projection (f:=g)
    (continuousOn_const.mul (trig_cont w r).continuousOn) hf (h₂.trans h₁.symm)
  simp only [←sq] at h₁
  exact h₁.symm.trans_le le

variable {u : Form} (h : Regular u) (w : Wave)

theorem spectrum_bessel {x : ℝ} (hx : x ∈ polar) :
    weight w * eng (spectrum h w) w.m w.n x ≤ ∫ y in square, density u (x,y) := by
  have a := coeff_sq w false (tor_cont (h.cext 0) hx)
  have b := coeff_sq w true (tor_cont (h.cext 1) hx)
  have c := coeff_sq w true (show ContinuousOn (verticalRow u x) square from
    (tor_cont (h.cext 2) hx).add (continuousOn_const.mul (tor_cont (h.cext 1) hx)))
  have e : eng (spectrum h w) w.m w.n x =
      (first (spectrum h w) w.m w.n x ^ 2 +
        (sin x * Y w.n ((spectrum h w).A x) ((spectrum h w).V x))^2 +
        third (spectrum h w) w.m w.n x ^ 2) / sin x := rfl
  rw [e,(spectrum_rows h w hx).1,(spectrum_rows h w hx).2.1,spectrum_vertical h w hx,
    tor_energy h.cext hx,←mul_div_assoc,mul_add,mul_add,mul_pow,mul_left_comm (weight w) (sin x^2)]
  exact div_le_div_of_nonneg_right (add_le_add (add_le_add a (mul_le_mul_of_nonneg_left b
    (sq_nonneg _))) c) (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)

structure ClosedLink (u : Form) : Prop extends Regular u where
  energy : ContinuousOn (density u) box
  axes : ∀ z ∈ box, sin z.1 = 0 → exterior u 0 z = 0 ∧
    exterior u 2 z + cos z.1 * exterior u 1 z = 0

theorem spectrum_finite (hu : ClosedLink u) :
    Finite (spectrum hu.toRegular w) w.m w.n := by
  let b := spectrum hu.toRegular w
  have endpts {x : ℝ} (hx : x ∈ ({0,π} : Set ℝ)) : x ∈ polar ∧ sin x = 0 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> simp [polar,pi_pos.le]
  constructor
  · intro x hx
    obtain ⟨hi,hs⟩ := endpts hx
    rw [(spectrum_rows hu.toRegular w hi).1,sliceCoeff,coeff]
    have eq : (∫ y in square, trig w false y * exterior u 0 (x,y)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
        rw [(hu.axes (x,y) ⟨hi,hy⟩ hs).1,mul_zero]
    rw [eq,zero_div]
  · intro x hx
    obtain ⟨hi,hs⟩ := endpts hx
    rw [spectrum_vertical hu.toRegular w hi,coeff]
    have eq : (∫ y in square, trig w true y * verticalRow u x y) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy =>
        mul_eq_zero_of_right _ (hu.axes (x,y) ⟨hi,hy⟩ hs).2
    rw [eq,zero_div]
  · have hp := weight_pos w
    have hm : AEStronglyMeasurable (eng b w.m w.n) (volume.restrict polar) := by
      have a := (b.ca.aestronglyMeasurable (μ:=volume) measurableSet_Icc).aemeasurable
      have p := (b.cp.aestronglyMeasurable (μ:=volume) measurableSet_Icc).aemeasurable
      have c := (b.cc.aestronglyMeasurable (μ:=volume) measurableSet_Icc).aemeasurable
      have d := (b.cu.aestronglyMeasurable (μ:=volume) measurableSet_Icc).aemeasurable
      have v := (b.cv.aestronglyMeasurable (μ:=volume) measurableSet_Icc).aemeasurable
      apply AEMeasurable.aestronglyMeasurable
      unfold eng E X Z Y
      fun_prop
    have hi := (average_cont hu.energy).integrableOn_compact (μ:=volume) isCompact_Icc
    apply (hi.div_const (weight w)).mono_nonneg hm
    · filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=(0:ℝ)) (b:=π))] with x hx
      exact div_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
    · filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=(0:ℝ)) (b:=π))] with x hx
      exact (le_div_iff₀ hp).mpr ((mul_comm _ _).trans_le (spectrum_bessel hu.toRegular w hx))

def projectWave (hu : ClosedLink u) (v : Wave) : Wave :=
  ⟨spectrum hu.toRegular v,v.m,v.n,v.phase,spectrum_finite v hu⟩

end Ricci5.EguchiHanson.Link.Mode
