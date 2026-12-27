import Ricci5.KummerUpgradeDerivative

/-! # Reciprocal estimates at a regular point, without an imposed global gap -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bootstrap

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

def Away (F : Field) (C : ℝ) (z : Y) := F z ≠ 0 ∧ |(F z)⁻¹| ≤ C

theorem gap (k : Fraction α) (h : Local T α F z) (e : F z ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ y in 𝓝[slab T] z, Away F C y := by
  have a := h.cont k
  have c := (a.inv₀ e).abs
  exact ⟨|(F z)⁻¹|+1,by positivity,
    (a.eventually (eventually_ne_nhds e)).and (c.eventually
      (ge_mem_nhds (by change |(F z)⁻¹| < _; linarith)))⟩

theorem gap_sub (u : Away F C z) (v : Away F C y) (p : 0 ≤ C)
    (l : |F y-F z| ≤ M) : |(F y)⁻¹ - (F z)⁻¹| ≤ C * C * M := by
  rw [inv_sub_inv' v.1 u.1,abs_mul,abs_mul,abs_sub_comm (F z)]
  exact (mul_le_mul (mul_le_mul v.2 l (abs_nonneg _) p) u.2 (abs_nonneg _)
    (mul_nonneg p ((abs_nonneg _).trans l))).trans_eq (by ring)

theorem local_inv (k : Fraction α) (h : Local T α F z) (e : F z ≠ 0) :
    Local T α (fun y => (F y)⁻¹) z := by
  obtain ⟨C,p,l⟩ := gap k h e
  obtain ⟨D,d,M,_,_,v⟩ := h
  refine Local.of_bounds (M:=C) (N:=C*C*M) (fun _ g => g.1.2) ?_ (inter_mem l d)
  intro x a y b r i u
  exact (gap_sub a.1 b.1 p (v a.2 b.2 i u)).trans_eq (by ring)

theorem half_inv (k : Fraction α) (h : First T α F z) (e : F z ≠ 0) :
    Half T α (fun y => (F y)⁻¹) z := by
  obtain ⟨C,p,l⟩ := gap k h.zero e
  obtain ⟨D,d,M,b,_,v⟩ := h.half
  refine ⟨_,inter_mem l d,C+C*C*M,by positivity,fun _ g => g.1.2.trans
    (le_add_of_nonneg_right (by positivity)),?_⟩
  intro x a y w r i u s
  apply (gap_sub a.1 w.1 p (v a.2 w.2 i u s)).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left p) (by positivity)

theorem ds_inv (h : SpatialAt F z) (e : F z ≠ 0) (i : Ix) :
    ds i (fun y => (F y)⁻¹) z = -(ds i F z * (F z)⁻¹ * (F z)⁻¹) := by
  change fderiv ℝ ((fun s : ℝ => s⁻¹) ∘ slice F z.1) z.2 _ = _
  rw [fderiv_comp z.2 (differentiableAt_inv e) h,fderiv_inv]
  simp [ds,slice,pow_two,mul_assoc]

theorem first_inv (k : Fraction α) (h : First T α F z) (e : F z ≠ 0) :
    First T α (fun y => (F y)⁻¹) z := by
  have n := local_inv k h.zero e
  have q := (h.zero.cont k).eventually (eventually_ne_nhds e)
  refine ⟨?_,n,half_inv k h e,fun i => ?_⟩
  · filter_upwards [q,h.near] with y p v
    exact (show DifferentiableAt ℝ _ _ from v).inv p
  apply (((h.one i).mul n).mul n).neg.congr
  filter_upwards [q,h.near] with y p v using (ds_inv v p i).symm

end Ricci5.Bootstrap
