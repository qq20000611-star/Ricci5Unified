import Ricci5.KummerOrbitPrescribedExterior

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric


section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def along (v : C2) (B : C2 → E) := fun x => fderiv ℝ B x v

def jetList : List C2 → (C2 → E) → C2 → E
  | [], B => B
  | v :: l, B => jetList l (along v B)

theorem jet_smooth (l : List C2) {B : C2 → E} {x : C2} (h : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (jetList l B) x := by
  induction l generalizing B with
  | nil => exact h
  | cons v l ih => exact ih ((h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)

theorem jet_germ (l : List C2) {B Z : C2 → E} {x : C2} (h : B =ᶠ[𝓝 x] Z) :
    jetList l B =ᶠ[𝓝 x] jetList l Z := by
  induction l generalizing B Z with
  | nil => exact h
  | cons v l ih =>
    apply ih (B:=along v B) (Z:=along v Z)
    filter_upwards [eventually_eventually_nhds.mpr h] with z hz
    exact DFunLike.congr_fun (EventuallyEq.fderiv_eq (𝕜:=ℝ) hz) v

theorem jet_append (l m : List C2) (B : C2 → E) :
    jetList (l ++ m) B = jetList m (jetList l B) := by
  induction l generalizing B with
  | nil => rfl
  | cons v l ih => exact ih _

theorem jet_add (l : List C2) {B Z : C2 → E} {x : C2}
    (h : ContDiffAt ℝ ∞ B x) (g : ContDiffAt ℝ ∞ Z x) :
    jetList l (B+Z) x = jetList l B x + jetList l Z x := by
  induction l generalizing B Z with
  | nil => rfl
  | cons v l ih =>
    have ge : along v (B+Z) =ᶠ[𝓝 x] along v B + along v Z := by
      filter_upwards [(h.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
        (g.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with z hb hz
      unfold along
      rw [fderiv_add (hb.differentiableAt (by simp)) (hz.differentiableAt (by simp))]
      rfl
    exact (jet_germ l ge).self_of_nhds.trans
      (ih (jet_smooth [v] h) (jet_smooth [v] g))

theorem jet_linear (l : List C2) (L : E →L[ℝ] F) {B : C2 → E} {x : C2}
    (h : ContDiffAt ℝ ∞ B x) : jetList l (L ∘ B) x = L (jetList l B x) := by
  induction l generalizing B with
  | nil => rfl
  | cons v l ih =>
    have ge : along v (L ∘ B) =ᶠ[𝓝 x] L ∘ along v B := by
      filter_upwards [(h.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with z hb
      exact DFunLike.congr_fun (L.hasFDerivAt.comp z
        (hb.differentiableAt (by simp)).hasFDerivAt).fderiv v
    exact (jet_germ l ge).self_of_nhds.trans (ih (jet_smooth [v] h))

end

theorem jet_two (l : List C2) (B : C2 → Two) : jetList l B = mixedTwo l B := by
  induction l generalizing B with
  | nil => rfl
  | cons v l ih => exact ih _

end Ricci5.Kummer.Forms.IndependentMarking
