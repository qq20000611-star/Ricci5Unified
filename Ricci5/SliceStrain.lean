import Ricci5.SliceGauss

/-! The lapse and shift of a positive metric recover the second form from
the axial derivative of the fibre metric and its Lie derivative along the
shift. These formulas take no axial derivatives of the shift. -/

noncomputable section
open Filter Topology Matrix
namespace Ricci5.LocalMetric
variable {d : ℕ}
local notation "D" => partialDeriv

def lapse (G : CoordinateMatrix (d+1)) : ℝ := (Real.sqrt (G⁻¹ 0 0))⁻¹

theorem lapse_pos {G : CoordinateMatrix (d+1)} (h : G.PosDef) : 0 < lapse G :=
  inv_pos.mpr (Real.sqrt_pos.mpr (metric_diag_pos h.inv 0))

theorem shift_lowers {G : CoordinateMatrix (d+1)} (h : G.PosDef) :
    tangents G *ᵥ sliceShift G = fun i => G i.succ 0 := by
  rw [sliceShift, Matrix.mulVec_mulVec, (tangents G).mul_nonsing_inv
    (isUnit_iff_ne_zero.mpr (tangents_posDef h).det_pos.ne'), one_mulVec]

variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {z : ℝ} {p : CoordinateSpace d}

def restrictedShift (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)) (z : ℝ)
    (y : CoordinateSpace d) : CoordinateSpace d := sliceShift (g (insertSlice z y))

theorem shift_diff (h : RegularAt g (insertSlice z p)) (i : Fin d) :
    DifferentiableAt ℝ (fun y => restrictedShift g z y i) p := by
  have hi (k : Fin d) := (FirstJetLimit.inv_entry h.induced.constantJets.entries
    h.induced.at_point.det_pos.ne' i k).limit_diff
  change DifferentiableAt ℝ (fun y => ∑ k, (induced g z y)⁻¹ i k * g (insertSlice z y) k.succ 0) p
  apply DifferentiableAt.fun_sum
  intro k _
  exact (hi k).mul (((h.smooth k.succ 0).comp p (insertSlice_smooth z).contDiffAt).differentiableAt (by norm_num))

/-- Components of L_β h for the horizontal metric h. -/
def lieShift (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)) (z : ℝ) (p : CoordinateSpace d)
    (i j : Fin d) : ℝ :=
  ∑ k, (restrictedShift g z p k * D (fun y => induced g z y i j) k p +
    induced g z p k j * D (fun y => restrictedShift g z y k) i p +
    induced g z p i k * D (fun y => restrictedShift g z y k) j p)

def axialStrain (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)) (z : ℝ)
    (p : CoordinateSpace d) : CoordinateMatrix d := fun i j =>
  D (fun y => g y i.succ j.succ) 0 (insertSlice z p) - lieShift g z p i j

private theorem derivative_mixed (h : RegularAt g (insertSlice z p)) (i j : Fin d) :
    D (fun y => g y j.succ 0) i.succ (insertSlice z p) =
      ∑ k, (D (fun y => induced g z y j k) i p * restrictedShift g z p k +
        induced g z p j k * D (fun y => restrictedShift g z y k) i p) := by
  have he : (fun y => g (insertSlice z y) j.succ 0) =ᶠ[𝓝 p]
      fun y => ∑ k, induced g z y j k * restrictedShift g z y k :=
    ((insertSlice_smooth z).continuous.continuousAt.eventually h.positive).mono fun _ hy =>
      (congrFun (shift_lowers hy) j).symm
  have hs (k : Fin d) := (h.induced.smooth j k).differentiableAt (by norm_num)
  rw [← partial_slice ((h.smooth j.succ 0).differentiableAt (by norm_num)), partial_germ_eq he,
    partial_sum_at (f := fun k y => induced g z y j k * restrictedShift g z y k)
      (fun k => (hs k).mul (shift_diff h k))]
  simp_rw [partial_mul_at (hs _) (shift_diff h _)]

private theorem normalize_normal (v w : ℝ) (hv : 0 < v) :
    2*(Real.sqrt v)⁻¹ * (-(w*v/Real.sqrt v)) = -2*w := by
  have aux (r : ℝ) (hr : r ≠ 0) : 2*r⁻¹ * (-(w*r^2/r)) = -2*w := by
    field_simp
  simpa only [Real.sq_sqrt hv.le] using aux (Real.sqrt v) (Real.sqrt_pos.mpr hv).ne'

theorem secondForm_strain (h : RegularAt g (insertSlice z p)) (i j : Fin d) :
    2 * lapse (g (insertSlice z p)) * secondForm g (insertSlice z p) i j = axialStrain g z p i j := by
  let x := insertSlice z p
  have hs := metric_diag_pos h.at_point.inv 0
  have hab : 2*lapse (g x)*secondForm g x i j =
      -2*(firstKind g x 0 i.succ j.succ -
        ∑ l : Fin d, firstKind g x l.succ i.succ j.succ * restrictedShift g z p l) := by
    unfold lapse secondForm normalCoeff
    rw [normal_shift h.at_point]
    change 2*(Real.sqrt ((g x)⁻¹ 0 0))⁻¹ *
      (-((firstKind g x 0 i.succ j.succ - ∑ l : Fin d, firstKind g x l.succ i.succ j.succ *
        restrictedShift g z p l) * (g x)⁻¹ 0 0 / Real.sqrt ((g x)⁻¹ 0 0))) = _
    exact normalize_normal _ _ hs
  let β := restrictedShift g z
  let H := induced g z
  let m (i j k : Fin d) := D (fun y => H y j k) i p * β p k + H p j k * D (fun y => β y k) i p
  have hm (u v : Fin d) : D (fun y => g y v.succ 0) u.succ x = ∑ k, m u v k := derivative_mixed h u v
  have hsum : 2*(∑ k : Fin d, firstKind g x k.succ i.succ j.succ * β p k) -
      (∑ k, m i j k) - (∑ k, m j i k) = -lieShift g z p i j := by
    unfold lieShift
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [x, m, H, β]
    rw [← firstKind_induced h, real_metric_symm h.induced.at_point k j]
    unfold firstKind
    ring
  have hzero : 2*firstKind g x 0 i.succ j.succ = D (fun y => g y j.succ 0) i.succ x +
      D (fun y => g y i.succ 0) j.succ x - D (fun y => g y i.succ j.succ) 0 x := by
    unfold firstKind
    ring
  change 2*lapse (g x)*secondForm g x i j = D (fun y => g y i.succ j.succ) 0 x - lieShift g z p i j
  dsimp only [β] at hsum
  linarith only [hab, hzero, hsum, hm i j, hm j i]

theorem axialStrain_symm (h : RegularAt g (insertSlice z p)) (i j : Fin d) :
    axialStrain g z p i j = axialStrain g z p j i := by
  rw [← secondForm_strain h, ← secondForm_strain h, secondForm_symm h i j]

end Ricci5.LocalMetric
