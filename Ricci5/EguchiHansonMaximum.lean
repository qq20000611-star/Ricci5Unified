import Ricci5.EguchiHansonExhaustion

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A maximum principle across the entire two-chart exceptional bundle.
Sublevel sets of the fibre norm are compact modulo the actual degree −2
chart transition, and the zero section is included in the same argument. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.EHMaximum
open CanonicalForm CapMetric

/-- Equality of the two chart representatives under (s,k) ↦ (s⁻¹,s²k). -/
def Compatible (f : Bool → C2 → ℝ) : Prop :=
  ∀ i p, p.1≠0 → f (!i) (affineChange p)=f i p

private theorem compact_patch_max {f : Bool → C2 → ℝ} (hf : ∀ i, Continuous (f i))
    (hglue : Compatible f) {L : ℝ} (hL : 0<L) :
    ∃ i p, fibreSquare p≤L ∧ ∀ j y, fibreSquare y≤L → f j y≤f i p := by
  let S : Set C2 := (closedBall (0:ℂ) 1 ×ˢ closedBall (0:ℂ) (L+1)) ∩ (fibreSquare ⁻¹' Iic L)
  have hK : IsCompact S :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_Iic.preimage fibreSquare_smooth.continuous)
  have h₀ : S.Nonempty := by
    refine ⟨(0,0),?_⟩
    simp [S,fibreSquare,hL.le,show (0:ℝ)≤L+1 by linarith]
  have hc (i : Bool) := hK.exists_isMaxOn h₀ (hf i).continuousOn
  let pick (i : Bool) := (hc i).choose
  have spec (i : Bool) : pick i∈S ∧ IsMaxOn (f i) S (pick i) := (hc i).choose_spec
  obtain ⟨i,_,hbest⟩ := Finset.exists_max_image Finset.univ (fun j => f j (pick j)) Finset.univ_nonempty
  refine ⟨i,pick i,(spec i).1.2,?_⟩
  have member {y : C2} (hs : ‖y.1‖≤1) (hr : fibreSquare y≤L) : y∈S := by
    refine ⟨⟨mem_closedBall_zero_iff.mpr hs,mem_closedBall_zero_iff.mpr ?_⟩,hr⟩
    have hw : 1 ≤ CapMetric.weight y.1 := le_add_of_nonneg_right (Complex.normSq_nonneg _)
    have hw' : 1≤CapMetric.weight y.1^2 := one_le_pow₀ hw
    have hnorm : ‖y.2‖^2≤fibreSquare y := by
      rw [←Complex.normSq_eq_norm_sq]
      exact le_mul_of_one_le_right (Complex.normSq_nonneg _) hw'
    nlinarith [sq_nonneg (‖y.2‖-1)]
  intro j y hy
  have hbound (j : Bool) {z : C2} (hz : z∈S) : f j z≤f i (pick i) :=
    ((spec j).2 hz).trans (hbest j (Finset.mem_univ _))
  by_cases hs : ‖y.1‖≤1
  · exact hbound j (member hs hy)
  · have hn : y.1≠0 := by intro h; simp [h] at hs
    rw [←hglue j y hn]
    apply hbound (!j) (member _ ((fibreSquare_change hn).le.trans hy))
    change ‖y.1⁻¹‖≤1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_ge hs)

/-- A positive value of a continuous decaying scalar forces a local
maximum after adding a small positive multiple of the fibre exhaustion. -/
theorem nonpos_of_no_barrier_max {f : Bool → C2 → ℝ}
    (hs : ∀ i, Continuous (f i)) (hglue : Compatible f)
    (hinfty : ∀ ε : ℝ, 0<ε → ∃ R : ℝ, ∀ i p, R≤fibreSquare p → f i p≤ε)
    (hnomax : ∀ i p η, 0<η → ¬ IsLocalMax (fun y => f i y+η*fibreSquare y) p) :
    ∀ j x, f j x≤0 := by
  intro j x
  by_contra! hp
  let ε := f j x/4
  have hε : 0<ε := by dsimp [ε]; positivity
  obtain ⟨R,H⟩ := hinfty ε hε
  let L := max R (fibreSquare x)+1
  have hR : R<L := by dsimp [L]; linarith [le_max_left R (fibreSquare x)]
  have hX : fibreSquare x<L := by dsimp [L]; linarith [le_max_right R (fibreSquare x)]
  have hL := (fibreSquare_nonneg x).trans_lt hX
  let η := ε/L
  have hη : 0<η := div_pos hε hL
  have hηL : η*L=ε := div_mul_cancel₀ _ hL.ne'
  let g (i : Bool) (p : C2) := f i p+η*fibreSquare p
  have hg (i : Bool) : Continuous (g i) := (hs i).add (continuous_const.mul fibreSquare_smooth.continuous)
  have hgg : Compatible g := by
    intro i p hz
    dsimp [g]; rw [hglue i p hz,fibreSquare_change hz]
  obtain ⟨i,p,hr,hbest⟩ := compact_patch_max hg hgg hL
  have hb := hbest j x hX.le
  have hstrict : fibreSquare p<L := by
    refine lt_of_le_of_ne hr ?_
    intro he
    have hf := H i p (he ▸ hR.le)
    change f j x+η*fibreSquare x≤f i p+η*fibreSquare p at hb
    rw [he,hηL] at hb
    have := mul_nonneg hη.le (fibreSquare_nonneg x)
    dsimp [ε] at *; linarith
  have hlm : IsLocalMax (g i) p := by
    filter_upwards [(isOpen_lt fibreSquare_smooth.continuous continuous_const).mem_nhds hstrict] with y hy
    exact hbest i y hy.le
  exact hnomax i p η hη hlm

/-- For the uncut EH metric in the two affine charts, every smooth scalar
with nonnegative Kähler Laplacian and nonpositive limsup at infinity is nonpositive. -/
theorem subharmonic_nonpos {a : ℝ} (ha : 0<a) {f : Bool → C2 → ℝ}
    (hs : ∀ i, ContDiff ℝ 2 (f i)) (hglue : Compatible f)
    (hΔ : ∀ i p, 0≤lap a (f i) p)
    (hinfty : ∀ ε : ℝ, 0<ε → ∃ R : ℝ, ∀ i p, R≤fibreSquare p → f i p≤ε) :
    ∀ j x, f j x≤0 := by
  apply nonpos_of_no_barrier_max (fun i => (hs i).continuous) hglue hinfty
  intro i p η hη hlm
  have hc : Continuous (fun y => f i y+η*fibreSquare y) := (hs i).continuous.add (continuous_const.mul fibreSquare_smooth.continuous)
  have h₁ := lap_nonpos_at_max ha hc.continuousAt hlm
  change lap a (fun y => f i y+η*fibreSquare y) p ≤ 0 at h₁
  rw [lap_add_barrier (hs i)] at h₁
  exact (add_pos_of_nonneg_of_pos (hΔ i p) (mul_pos hη (lap_fibreSquare_pos ha p))).not_ge h₁

/-- Applied to a nonnegative energy density such as a squared one-form norm. -/
theorem decaying_subharmonic_zero {a : ℝ} (ha : 0<a) {f : Bool → C2 → ℝ}
    (hs : ∀ i, ContDiff ℝ 2 (f i)) (hglue : Compatible f)
    (hn : ∀ i p, 0≤f i p) (hΔ : ∀ i p, 0≤lap a (f i) p)
    (hinfty : ∀ ε : ℝ, 0<ε → ∃ R : ℝ, ∀ i p, R≤fibreSquare p → f i p≤ε) :
    ∀ i p, f i p=0 := fun i p => le_antisymm (subharmonic_nonpos ha hs hglue hΔ hinfty i p) (hn i p)

end Ricci5.Kummer.EHMaximum
