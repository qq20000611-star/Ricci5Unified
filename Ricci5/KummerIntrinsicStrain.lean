import Ricci5.KummerIntrinsicTangential

/-! # The strain formula for the C¹ metric read through an isometry -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open EguchiHanson LocalMetric AdaptedGeometry Matrix
open scoped ContDiff
variable {g h : MetricField} {F P : Space5 → Space5} {x : Space5}
  {z : ℝ} {u : Space4}

local notation "D" => partialDeriv
variable {B : MetricField} {p : Space4}

private theorem shift_one (h : Low g B F (insertSlice z p)) (i : Fin 4) :
    DifferentiableAt ℝ (fun y => restrictedShift g z y i) p := by
  have sm (l k : Fin 4) : ContDiffAt ℝ 1 (fun y => induced g z y l k) p :=
    (h.one l.succ k.succ).comp p ((insertSlice_smooth z).contDiffAt.of_le (by norm_num))
  have hi := inverse_entries sm (tangents_posDef h.pos).det_pos.ne'
  change DifferentiableAt ℝ (fun y => ∑ k, (induced g z y)⁻¹ i k * g (insertSlice z y) k.succ 0) p
  apply DifferentiableAt.fun_sum
  intro k _
  exact ((hi i k).differentiableAt (by norm_num)).mul ((h.diff k.succ 0).comp p
    ((insertSlice_smooth z).differentiable (by norm_num) p))

private theorem first_slice (h : Low g B F (insertSlice z p)) (l i j : Fin 4) :
    firstKind (induced g z) p l i j = firstKind g (insertSlice z p) l.succ i.succ j.succ := by
  unfold firstKind
  simp only [induced, tangents, submatrix_apply, partial_slice (h.diff _ _)]

private theorem derivative_mixed (h : Low g B F (insertSlice z p)) (i j : Fin 4) :
    D (fun y => g y j.succ 0) i.succ (insertSlice z p) =
      ∑ k, (D (fun y => induced g z y j k) i p * restrictedShift g z p k +
        induced g z p j k * D (fun y => restrictedShift g z y k) i p) := by
  have he : (fun y => g (insertSlice z y) j.succ 0) =ᶠ[𝓝 p]
      fun y => ∑ k, induced g z y j k * restrictedShift g z y k :=
    ((insertSlice_smooth z).continuous.continuousAt.eventually h.positive).mono fun _ hy =>
      (congrFun (shift_lowers hy) j).symm
  have hs (k : Fin 4) : DifferentiableAt ℝ (fun y => induced g z y j k) p :=
    ((h.one j.succ k.succ).comp p ((insertSlice_smooth z).contDiffAt.of_le (by norm_num))).differentiableAt (by norm_num)
  rw [← partial_slice ((h.one j.succ 0).differentiableAt (by norm_num)), partial_germ_eq he,
    partial_sum_at (f := fun k y => induced g z y j k * restrictedShift g z y k)
      (fun k => (hs k).mul (shift_one h k))]
  simp_rw [partial_mul_at (hs _) (shift_one h _)]

private theorem normalize_normal (v w : ℝ) (hv : 0 < v) :
    2*(Real.sqrt v)⁻¹ * (-(w*v/Real.sqrt v)) = -2*w := by
  have aux (r : ℝ) (hr : r ≠ 0) : 2*r⁻¹ * (-(w*r^2/r)) = -2*w := by
    field_simp
  simpa only [Real.sq_sqrt hv.le] using aux (Real.sqrt v) (Real.sqrt_pos.mpr hv).ne'

theorem Low.strain_eq (h : Low g B F (insertSlice z p)) (i j : Fin 4) :
    2 * lapse (g (insertSlice z p)) * secondForm g (insertSlice z p) i j = axialStrain g z p i j := by
  let x := insertSlice z p
  have hs := metric_diag_pos h.pos.inv 0
  have hab : 2*lapse (g x)*secondForm g x i j =
      -2*(firstKind g x 0 i.succ j.succ -
        ∑ l : Fin 4, firstKind g x l.succ i.succ j.succ * restrictedShift g z p l) := by
    unfold lapse secondForm normalCoeff
    rw [normal_shift h.pos]
    change 2*(Real.sqrt ((g x)⁻¹ 0 0))⁻¹ *
      (-((firstKind g x 0 i.succ j.succ - ∑ l : Fin 4, firstKind g x l.succ i.succ j.succ *
        restrictedShift g z p l) * (g x)⁻¹ 0 0 / Real.sqrt ((g x)⁻¹ 0 0))) = _
    exact normalize_normal _ _ hs
  let β := restrictedShift g z
  let H := induced g z
  let m (i j k : Fin 4) := D (fun y => H y j k) i p * β p k + H p j k * D (fun y => β y k) i p
  have hm (u v : Fin 4) : D (fun y => g y v.succ 0) u.succ x = ∑ k, m u v k := derivative_mixed h u v
  have hsum : 2*(∑ k : Fin 4, firstKind g x k.succ i.succ j.succ * β p k) -
      (∑ k, m i j k) - (∑ k, m j i k) = -lieShift g z p i j := by
    unfold lieShift
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [x, m, H, β]
    rw [← first_slice h, real_metric_symm (show (induced g z p).PosDef from tangents_posDef h.pos) k j]
    unfold firstKind
    ring
  have hzero : 2*firstKind g x 0 i.succ j.succ = D (fun y => g y j.succ 0) i.succ x +
      D (fun y => g y i.succ 0) j.succ x - D (fun y => g y i.succ j.succ) 0 x := by
    unfold firstKind
    ring
  change 2*lapse (g x)*secondForm g x i j = D (fun y => g y i.succ j.succ) 0 x - lieShift g z p i j
  dsimp only [β] at hsum
  linarith only [hab, hzero, hsum, hm i j, hm j i]

end Ricci5.Intrinsic
