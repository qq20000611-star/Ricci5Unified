import Ricci5.KummerBoltRateEnergy

/-! # Conversion from the intrinsic unit ball to a coordinate ball -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltRate

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
open Kummer.PeriodFrame (magnitude)
open CapScale (dilate)
open AxialRate (velocity accel)
open CapLimit (place jac Model)
variable {V : ALE.Spin} {x y : E} {p q : C2} {Q r s t u a b M T : ℝ}
   {d : Bool} {F : Fibre} {U : Bool → J → Field} {z : Y}

variable [FlatShape]

def mass (V : ALE.Spin) (p : C2) (x : E) :=
  value (BaseMetric.stack (Mark.affine V p)) x x

theorem mass_eq (V : ALE.Spin) (p : C2) (x : E) :
    mass V p x = height x^2 + energy (EHBolt.momentum (magnitude V) p) 1 p (lateral x) := by
  rw [mass,BaseMetric.value_stack (Mark.affine_symm _ _),Mark.affine_diag,pow_two]
  rfl

theorem norm_bound (l : magnitude V = 1) (m : ‖p.1‖ ≤ 1)
    (e : mass (spin V p) (unit p) x ≤ 1) : ‖x‖ ≤ 8 := by
  have k := region l p
  have u : ‖(unit p).1‖ ≤ 1 := m
  rw [mass_eq] at e
  have s := limits u k ((le_add_of_nonneg_left (sq_nonneg _)).trans e)
  have b := coframe u (normalized p).1 s.1 s.2
  have g : 0 < EHBolt.momentum (magnitude (spin V p)) (unit p) := zero_lt_one.trans_le k.1
  have a : height x^2 ≤ 1 := (le_add_of_nonneg_right (by
    unfold energy
    simp only [Complex.normSq_eq_norm_sq]
    positivity)).trans e
  apply le_of_sq_le_sq _ (by norm_num)
  rw [norm_sq]
  linarith [pow_le_pow_left₀ (norm_nonneg _) s.1 2,pow_le_pow_left₀ (norm_nonneg _) b 2]

theorem change (h : p.1 ≠ 0) (V : ALE.Spin) (x : E) :
    mass V (affineChange p) (jac p x) = mass V p x := by
  have g := (affineChange_analytic h).differentiableAt (by simp)
  rw [mass,mass,BaseMetric.value_stack (Mark.affine_symm _ _),
    BaseMetric.value_stack (Mark.affine_symm _ _),jac,Reframe.apply_lift,
    (g.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp only [lateral,height,flat.symm_apply_apply,ContinuousLinearMap.coe_restrictScalars']
  rw [Mark.switch_affine _ h]

theorem restore (h : Mark.Band V) (p : C2) (x : E) :
    mass (spin V p) (unit p) (CapLens.frame (span p)⁻¹ x) = mass V p x := by
  have r := pos p
  have k := h.rescale (inv_pos.mpr (sq_pos_of_pos r))
  have l := CapLens.pull_affine r k (unit p)
  rw [smul_inv_smul₀ (sq_pos_of_pos r).ne',←recover] at l
  have a : CapLens.frame (span p) (CapLens.frame (span p)⁻¹ x) = x := by
    simpa only [inv_inv] using CapLens.inverse (inv_pos.mpr r) x
  rw [mass,spin,←l,assign_value,a,mass]

end Ricci5.BoltRate
