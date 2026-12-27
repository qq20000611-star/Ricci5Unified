import Ricci5.KummerCapPeakAlternatives

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Coordinate-independent measurements on the resolved Kummer surface.
The metric is evaluated on genuine tangent vectors. Real one-forms
are represented by the real part of their complex-linear extension. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical

abbrev Energy := (y : Resolved) → SurfaceTangent y → ℝ

def length (H : Energy) (u : OneForm) (y : Resolved) : ℝ :=
  Real.sqrt (sSup (range (fun w => 2*(u y w).re - H y w)))

def size (P : BackgroundScale) (ν : ℝ) (H : Energy) (u : OneForm) (y : Resolved) : ℝ :=
  (fourth P.a y)^(ν/4) * length H u y

structure Represents (H : Energy) {y : Resolved}
    (T : C2 → SurfaceTangent y) (A : Mat) : Prop where
  positive : A.PosDef
  energy : ∀ v, coord v ⬝ᵥ (A *ᵥ coord v) = H y (T v)

theorem Represents.length_eq {H : Energy} {y : Resolved} {T : C2 → SurfaceTangent y} {A : Mat}
    (h : Represents H T A) (onto : Surjective T) {u : OneForm} {w : R}
    (eval : ∀ v, w ⬝ᵥ coord v = (u y (T v)).re) :
    length H u y = Dilation.dualLength A w := by
  have max : IsGreatest (range (fun z => 2*(u y z).re - H y z)) (w ⬝ᵥ (A⁻¹ *ᵥ w)) := by
    constructor
    · refine ⟨T (coord.symm (A⁻¹ *ᵥ w)),?_⟩
      dsimp only
      rw [← eval,← h.energy,ContinuousLinearEquiv.apply_symm_apply,sharp_eq h.positive,
        dotProduct_comm _ w]
      ring
    · rintro t ⟨z,rfl⟩
      obtain ⟨v,rfl⟩ := onto z
      dsimp only
      rw [← eval,← h.energy]
      exact EHMaximum.RealChart.dual_test h.positive w (coord v)
  rw [length,max.csSup_eq,Dilation.dualLength]

def capTangent (b : Tip) (i : Bool) (q : affineDomain) : C2 → SurfaceTangent (chartParam b i q) :=
  ((ChartIndex.cap b i).atParam q).components.symm

theorem cap_surj (b : Tip) (i : Bool) (q : affineDomain) : Surjective (capTangent b i q) :=
  ((ChartIndex.cap b i).atParam q).components.symm.surjective

theorem cap_eval (u : OneForm) (b : Tip) (i : Bool) (q : affineDomain) (v : C2) :
    CapBlowup.original u b i (coord q.val) ⬝ᵥ coord v =
    (u (chartParam b i q) (capTangent b i q v)).re := by
  rw [CapBlowup.original,asReal,ContinuousLinearEquiv.symm_apply_apply,coeff_apply,
    representative_at u (.cap b i) q,chart_eval]
  rfl

theorem cap_size {P : BackgroundScale} {ν : ℝ} {H : Energy} {u : OneForm}
    {b : Tip} {i : Bool} {q : affineDomain} {m : R → Mat}
    (h : Represents H (capTangent b i q) (m (coord q.val))) :
    size P ν H u (chartParam b i q) = CapBlowup.weighted P ν u b i m q := by
  rw [size,CapBlowup.weighted,h.length_eq (cap_surj b i q) (cap_eval u b i q)]

end Physical
end Ricci5.Kummer.Concentration
