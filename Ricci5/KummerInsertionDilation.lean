import Ricci5.KummerInsertionMode

/-! # Commutation of the compact insertion with a change of bolt scale -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Insertion

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt Kummer.CapScale
open PeriodFrame (lift magnitude)
open ALE (Spin)
open CapWrite (put axes emission)
variable [FlatShape] {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

theorem compact (h : 0 < r) (d : Bool) (a : ℝ) (u : Spin) (p i : C2) :
    ALE.compactMode d (r*a) u (dilate r p) (dilate r i) = ALE.compactMode d a u p i := by
  rw [ALE.compactMode,mul_pow,mode h,Mark.dilate_momentum,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq h.le,ALE.coreCut,ALE.compactMode,ALE.coreCut,
    show 6*(r*a)=r*(6*a) by ring,mul_div_mul_left _ _ h.ne']

theorem emission_eq (h : 0 < r) (d : Bool) (a : ℝ) (u : Spin) (p i j : C2) :
    emission (r*a) u d (dilate r p) (dilate r i) (dilate r j) =
      emission a u d p i j := by
  have e : dilate r i + dilate r j = dilate r (i+j) := by simp [dilate,smul_add]
  rw [(CapWrite.symmetric _ _ _ _).polar,(CapWrite.symmetric a u d p).polar,e]
  simp only [CapWrite.diag,compact h]

omit [FlatShape] in
theorem axes_eq (h : 0 < r) (k : Mark.Band v) (u : Spin) :
    axes (r^2 • v) u = axes v u := by
  have q := (k.rescale (sq_pos_of_pos h)).scale_pos
  rw [axes,axes,PeriodFrame.lift_scale _ (sq_pos_of_pos h),
    CapWrite.factor (a:=ALE.radius (r^2 • v)) q,CapWrite.factor (a:=ALE.radius v) k.scale_pos]

theorem put_eq (h : 0 < r) (k : Mark.Band v) (d : Bool) (u : Spin) (p i j : C2) :
    put (r^2 • v) u d (dilate r p) (dilate r i) (dilate r j) =
      put v u d p i j := by
  have e : ALE.radius (r^2 • v) = r * ALE.radius v := Mark.scale_rescale v h
  rw [put,e,axes_eq h k,emission_eq h,put]

end Ricci5.Insertion
