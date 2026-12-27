import Ricci5.KummerConcentrationExclusion

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Choose the size of each centred Eguchi–Hanson test cube before
choosing a background or a source. The inverse metric in its frozen
frame stays close to the normalized matrix throughout the cube. -/
noncomputable section
open Set Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm Schauder

def capTestEntry (p : C2) (i j : Fin 2) (x : E) : ℂ :=
  CenteredCap.pulledInverse p (CenteredCap.location p x) i j

theorem capTestEntry_smooth (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 × E => capTestEntry z.1 i j z.2) := by
  unfold capTestEntry
  have sm := (CenteredCap.inverse_smooth i j).comp (contDiff_fst.prodMk CenteredCap.location_smooth)
  simpa only [Function.comp_def] using sm

private def capSlopes (z : C2 × E) (i j : Fin 2) := fderiv ℝ (capTestEntry z.1 i j) z.2

private theorem capSlopes_continuous : Continuous capSlopes := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have sm : ContDiff ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun z : C2 × E => capTestEntry z.1 i j)) := by
    have coord : ContDiff ℝ (⊤ : ℕ∞) (fun z : (C2 × E) × E => (z.1.1,z.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
    change ContDiff ℝ (⊤ : ℕ∞) (fun z : (C2 × E) × E => capTestEntry z.1.1 i j z.2)
    simpa only [Function.comp_def] using (capTestEntry_smooth i j).comp coord
  unfold capSlopes
  exact (sm.fderiv (n:=0) contDiff_snd (by simp)).continuous

private def capSlopeBound (p : C2) : ℝ :=
  sSup ((fun x : E => ‖capSlopes (p,x)‖) '' closedBall 0 1)

private theorem capSlope_le (p : C2) {x : E} (hx : x ∈ closedBall (0:E) 1) :
    ‖capSlopes (p,x)‖ ≤ capSlopeBound p := by
  have c : Continuous (fun y : E => ‖capSlopes (p,y)‖) :=
    (capSlopes_continuous.comp (continuous_const.prodMk continuous_id)).norm
  exact le_csSup ((isCompact_closedBall (0:E) 1).image c).bddAbove ⟨x,hx,rfl⟩

private theorem capSlope_nonneg (p : C2) : 0 ≤ capSlopeBound p :=
  (norm_nonneg _).trans (capSlope_le p (mem_closedBall_self zero_le_one))

/-- A single radius for all four complex entries of the inverse metric. -/
def capTestRadius (p : C2) : ℝ := (1/64)/(1 + capSlopeBound p)

theorem capTestRadius_pos (p : C2) : 0 < capTestRadius p :=
  div_pos (by norm_num) (add_pos_of_pos_of_nonneg one_pos (capSlope_nonneg p))

theorem capTestRadius_le_one (p : C2) : capTestRadius p ≤ 1 :=
  (div_le_self (by norm_num : (0:ℝ) ≤ 1/64)
    (le_add_of_nonneg_right (capSlope_nonneg p))).trans (by norm_num)

/-- On every compact family of cap centres the radii have a common
strictly positive lower bound. -/
theorem capTestRadius_lower {K : Set C2} (hK : IsCompact K) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ K, d ≤ capTestRadius p := by
  obtain ⟨M,hM⟩ := (hK.prod (isCompact_closedBall (0:E) 1)).exists_bound_of_continuousOn
    capSlopes_continuous.continuousOn
  refine ⟨(1/64)/(1 + max 0 M),by positivity,fun p hp => ?_⟩
  apply div_le_div_of_nonneg_left (by norm_num) (add_pos_of_pos_of_nonneg one_pos (capSlope_nonneg p))
  apply add_le_add_right
  refine csSup_le ⟨_,0,mem_closedBall_self zero_le_one,rfl⟩ ?_
  rintro _ ⟨x,hx,rfl⟩
  exact (hM (p,x) ⟨hp,hx⟩).trans (le_max_right _ _)

private theorem entrySlope_le (p : C2) (i j : Fin 2) {x : E} (hx : x ∈ closedBall (0:E) 1) :
    ‖fderiv ℝ (capTestEntry p i j) x‖ ≤ capSlopeBound p :=
  ((norm_le_pi_norm (capSlopes (p,x) i) j).trans (norm_le_pi_norm (capSlopes (p,x)) i)).trans
    (capSlope_le p hx)

private theorem scaledSlope_le {p : C2} {h : ℝ} (hh : 0 ≤ h) (hd : h ≤ capTestRadius p) :
    h * capSlopeBound p ≤ 1/64 :=
  (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hh).trans
    ((le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos (capSlope_nonneg p))).mp hd)

theorem capTestRadius_fderiv {p : C2} {h : ℝ} (hd : h ≤ capTestRadius p)
    {x : E} (hx : x ∈ closedBall (0:E) h) (i j : Fin 2) :
    h * ‖fderiv ℝ (capTestEntry p i j) x‖ ≤ 1/64 := by
  have hh := (norm_nonneg _).trans (mem_closedBall_zero_iff.mp hx)
  exact (mul_le_mul_of_nonneg_left (entrySlope_le p i j
    (closedBall_subset_closedBall (hd.trans (capTestRadius_le_one p)) hx)) hh).trans (scaledSlope_le hh hd)

theorem capTestRadius_normalized {p : C2} {h : ℝ} (hd : h ≤ capTestRadius p)
    {x : E} (hx : x ∈ closedBall (0:E) h) (i j : Fin 2) :
    ‖capTestEntry p i j x - ![![(1:ℂ)/2,0],![0,2]] i j‖ ≤ 1/64 := by
  have hh := (norm_nonneg _).trans (mem_closedBall_zero_iff.mp hx)
  have sm : ContDiff ℝ (⊤ : ℕ∞) (capTestEntry p i j) := by
    have coord : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => (p,y)) :=
      contDiff_const.prodMk contDiff_id
    simpa only [Function.comp_def] using (capTestEntry_smooth i j).comp coord
  have z : capTestEntry p i j 0 = ![![(1:ℂ)/2,0],![0,2]] i j := by
    simp only [capTestEntry,CenteredCap.location,map_zero,CenteredCap.point_at_zero,
      CenteredCap.normalized_center]
  have m := (convex_closedBall (0:E) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => sm.differentiable (by simp) y) (fun _ hy => entrySlope_le p i j hy)
    (mem_closedBall_self zero_le_one) (closedBall_subset_closedBall (hd.trans (capTestRadius_le_one p)) hx)
  rw [z,sub_zero,mul_comm] at m
  exact m.trans ((mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hx)
    (capSlope_nonneg p)).trans (scaledSlope_le hh hd))

end Ricci5.Kummer.Concentration
