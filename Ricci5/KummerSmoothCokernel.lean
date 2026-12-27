import Ricci5.KummerRowAnnihilator

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 2200000

/-! The smooth annihilator of the three rows consists exactly of the
constant triples. This argument uses the actual relative family and no
topological Betti number or elliptic Fredholm theorem. -/

theorem adjoint_from_tests (M : IndependentMarking) {f : RowFunctions}
    (hf : ∀ i, ScalarSmoothOnK3 (f i)) (ha : M.AnnihilatesRows f) (y : Resolved) :
    M.adjointEquation y (rowGrad M.atlas f y) := by
  let F := M.atlas.frame y
  intro w
  obtain ⟨g,hg,hw⟩ := test_gradient F w
  have e : M.rowTest f g y = 0 := congrFun (M.rowTest_zero hf ha hg) y
  rw [rowTest,Fin.sum_univ_three,M.jacobian_formula (hf 0) hg,M.jacobian_formula (hf 1) hg,
    M.jacobian_formula (hf 2) hg,←add_div,←add_div,
    show chartTest M.atlas g y = w from hw] at e
  exact (div_eq_zero_iff.mp e).resolve_right (area_nonzero F.index)

theorem smooth_row_cokernel (M : IndependentMarking) (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {f : RowFunctions} (hf : ∀ i, ScalarSmoothOnK3 (f i)) :
    M.AnnihilatesRows f ↔ ∃ c : Period, ∀ i y, f i y = c i := by
  constructor
  · intro h
    exact M.adjoint_constant gap hf (M.adjoint_from_tests hf h)
  rintro ⟨c,hc⟩ a ha
  obtain ⟨hi,hz⟩ := M.paired_zero ha
  have z (i) : (∫ y, M.pairedDerivative a y i ∂flatMeasure) = 0 := congrFun hz i
  simp only [hc,integral_finsetSum _ (fun i _ => (hi i).const_mul (c i)),integral_const_mul,z,
    mul_zero,Finset.sum_const_zero]

theorem uniform_smooth_cokernel (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ R ∈ Ioo (0:ℝ) r, ∀ (p u : Tip → Period) (s : Tip → Bool)
      (M : IndependentMarking), M.Realizes (relativePeriod (R^8) p u) s →
      (∀ b, magnitude (p b+u b) ≤ C) → ∀ f : RowFunctions,
      (∀ i, ScalarSmoothOnK3 (f i)) →
      (M.AnnihilatesRows f ↔ ∃ c : Period, ∀ i y, f i y = c i) := by
  obtain ⟨r,hr,H⟩ := uniform_adjointGap C
  exact ⟨r,hr,fun R hR p u s M h hm _ hf => M.smooth_row_cokernel (H R hR p u s M h hm) hf⟩

open scoped Matrix
theorem smooth_augmented_row_cokernel (M : IndependentMarking)
    {p : Tip → Period} {s : Tip → Bool} (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8)
    (gap : ∀ y, adjointGap (M.wedgeDensity y)) {f : RowFunctions}
    (hf : ∀ i, ScalarSmoothOnK3 (f i))
    (ann : ∀ a : RealCovector, SmoothCovector a → ∀ v : Period,
      (∫ y, ∑ i, f i y * (M.pairedDerivative a y i + M.basisTerm v y i) ∂flatMeasure) = 0) :
    f = 0 := by
  have rows : M.AnnihilatesRows f := by
    intro a ha
    simpa only [basisTerm,Matrix.mulVec_zero,Pi.zero_apply,add_zero] using ann a ha 0
  obtain ⟨c,hc⟩ := (M.smooth_row_cokernel gap hf).mp rows
  let v := (intersection p)⁻¹ *ᵥ c
  have mv : moment (M.basisTerm v) = c := by
    rw [(M.basis_moment h v).2]
    exact Matrix.mulVec_mulVec _ _ _ |>.trans (by
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (gram_inverse hp).1),Matrix.one_mulVec])
  have hs : SmoothCovector (scalarDifferential M.atlas (fun _ => 0)) :=
    scalarDifferential_smooth _ contMDiff_const
  have test := ann _ hs v
  rw [(M.paired_kernel_iff hs).mpr (scalarDifferential_closed M.atlas contMDiff_const)] at test
  have eq (i) : (∫ y, M.basisTerm v y i ∂flatMeasure) = c i := congrFun mv i
  simp only [hc,Pi.zero_apply,zero_add,integral_finsetSum _ (fun i _ =>
    ((M.basis_moment h v).1 i).const_mul (c i)),integral_const_mul,eq] at test
  funext i y
  have zz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (c j))).mp test i
    (Finset.mem_univ _)
  exact (hc i y).trans (mul_self_eq_zero.mp zz)
end Ricci5.Kummer.Forms.IndependentMarking
