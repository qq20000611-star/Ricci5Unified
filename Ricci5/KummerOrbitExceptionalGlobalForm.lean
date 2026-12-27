import Ricci5.KummerOrbitExceptionalOverlap

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

abbrev GlobalModeForm := ∀ y : Resolved, RTangent y [⋀^Fin 2]→L[ℝ] ℝ

def modeRealization (M : IndependentMarking) (X : Resolved → Two) : GlobalModeForm :=
  fun y => (X y).compContinuousLinearMap (realFrame (M.atlas.frame y)).toContinuousLinearMap

def ModeSite.atTangent (s : ModeSite) (F : C2 → Two) {y : Resolved} (hy : y ∈ s.region) :
    RTangent y [⋀^Fin 2]→L[ℝ] ℝ :=
  (F (s.coord y)).compContinuousLinearMap (s.basis hy).symm.toContinuousLinearMap

variable {s t : ModeSite} {M : IndependentMarking} {X : Resolved → Two}
  {F G : C2 → Two}

theorem SiteRepresentative.same (h : SiteRepresentative s M X F)
    (k : SiteRepresentative t M X G) {y : Resolved} (hs : y ∈ s.region) (ht : y ∈ t.region) :
    s.atTangent F hs = t.atTangent G ht := by
  unfold ModeSite.atTangent
  rw [h.change k hs ht]
  ext w
  change G (t.coord y) (s.matrix t y ∘ ((s.basis hs).symm ∘ w)) =
    G (t.coord y) ((t.basis ht).symm ∘ w)
  congr 1
  funext i
  simp only [Function.comp_apply,s.matrix_apply t hs ht,ContinuousLinearEquiv.apply_symm_apply]

theorem ModeSite.realization (s : ModeSite) (M : IndependentMarking) (X : Resolved → Two)
    {y : Resolved} (hy : y ∈ s.region) :
    s.atTangent (s.read M X) hy = modeRealization M X y := by
  ext w
  let L := (s.basis hy).symm
  let R := realFrame (M.atlas.frame y)
  change s.read M X (s.coord y) (L ∘ w) = X y (R ∘ w)
  rw [show L ∘ w = ![L (w 0),L (w 1)] by funext i;fin_cases i <;> rfl,
    show R ∘ w = ![R (w 0),R (w 1)] by funext i;fin_cases i <;> rfl,
    s.read_apply M X hy]
  simp only [L,ContinuousLinearEquiv.apply_symm_apply]
  rfl

def GlobalRepresentative (M : IndependentMarking) (X : Resolved → Two) (H : GlobalModeForm) : Prop :=
  (∀ᵐ y ∂flatMeasure, H y = modeRealization M X y) ∧
  ∀ (s : ModeSite) (F : C2 → Two), SiteRepresentative s M X F →
    ∀ y, ∀ hy : y ∈ s.region, H y = s.atTangent F hy

theorem glue_mode_form (cover : ∀ y, ∃ (s : ModeSite) (F : C2 → Two),
    y ∈ s.region ∧ SiteRepresentative s M X F) :
    ∃! H, GlobalRepresentative M X H := by
  choose a f mem rep using cover
  let H : GlobalModeForm := fun y => (a y).atTangent (f y) (mem y)
  have matchSite (s : ModeSite) (F : C2 → Two) (h : SiteRepresentative s M X F)
      (y) (hy : y ∈ s.region) : H y = s.atTangent F hy :=
    (rep y).same h (mem y) hy
  refine ⟨H,⟨?_,matchSite⟩,?_⟩
  · have cov : (univ : Set Resolved) ⊆ ⋃ y, (a y).region :=
      fun y _ => mem_iUnion.mpr ⟨y,mem y⟩
    obtain ⟨u,sub⟩ := isCompact_univ.elim_finite_subcover _ (fun y => (a y).open_region) cov
    filter_upwards [ae_all_iff.mpr (fun i : ↥u => (rep i.val).ae)] with y hy
    obtain ⟨i,hi,q⟩ := mem_iUnion₂.mp (sub (mem_univ y))
    rw [matchSite _ _ (rep i) y q,←(a i).realization M X q]
    unfold ModeSite.atTangent
    rw [hy ⟨i,hi⟩ q]
  · intro K hk
    funext y
    exact hk.2 _ _ (rep y) y (mem y)

end Ricci5.Kummer.Forms.IndependentMarking
