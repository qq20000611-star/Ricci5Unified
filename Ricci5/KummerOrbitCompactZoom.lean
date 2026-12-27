import Ricci5.KummerOrbitSeedJet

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


theorem stretch_bound {r t H : ℝ} (hr : |r| ≤ H) (ht : |t| ≤ H)
    {v : C2} (hv : ‖v‖ ≤ 1) : ‖stretchMap r t v‖ ≤ H := by
  rw [Prod.norm_def] at hv
  change ‖(r • v.1,t • v.2)‖ ≤ H
  simp only [Prod.norm_def,norm_smul,Real.norm_eq_abs,max_le_iff]
  exact ⟨(mul_le_of_le_one_right (abs_nonneg _) (max_le_iff.mp hv).1).trans hr,
    (mul_le_of_le_one_right (abs_nonneg _) (max_le_iff.mp hv).2).trans ht⟩

theorem compact_zoom_jets {K : Set C2} (hk : IsCompact K) {H : ℝ} (hp : 0 ≤ H)
    (m : ℕ) : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : C2 → E}, ContDiff ℝ ∞ B →
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (o : C2) {r t : ℝ}, |r| ≤ H → |t| ≤ H →
      ∀ x, zoom o r t x ∈ K → ∀ l : List C2, Short l → l.length ≤ m →
      ‖jetList l (B ∘ zoom o r t) x‖ ≤ J := by
  induction m with
  | zero =>
    intro E _ _ B sm
    obtain ⟨J,bd⟩ := hk.exists_bound_of_continuousOn sm.continuous.continuousOn
    refine ⟨max 0 J,le_max_left _ _,?_⟩
    intro o r t _ _ x hx l _ len
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    exact (bd _ hx).trans (le_max_right _ _)
  | succ m ih =>
    intro E _ _ B sm
    obtain ⟨G,bg⟩ := hk.exists_bound_of_continuousOn sm.continuous.continuousOn
    have ds : ContDiff ℝ ∞ (fderiv ℝ B) := sm.fderiv_right (by simp)
    obtain ⟨J,jp,bd⟩ := ih ds
    refine ⟨max G (J*H),le_max_of_le_right (by positivity),?_⟩
    intro o r t hr ht x hx l hs len
    cases l with
    | nil => exact (bg _ hx).trans (le_max_left _ _)
    | cons v l =>
      obtain ⟨hv,ls⟩ : ‖v‖ ≤ 1 ∧ Short l := by simpa [Short] using hs
      let g := zoom o r t
      let L := ContinuousLinearMap.apply ℝ E (stretchMap r t v)
      have ge : along v (B ∘ g) = L ∘ (fderiv ℝ B ∘ g) := by
        funext z
        unfold along g
        rw [fderiv_comp _ (sm.differentiable (by simp) _)
          ((zoom_smooth _ _ _).differentiable (by simp) _),zoom_deriv]
        rfl
      rw [jetList,ge,jet_linear l L (ds.comp (zoom_smooth o r t)).contDiffAt]
      refine le_trans ?_ (le_max_right _ _)
      exact ((jetList l (fderiv ℝ B ∘ g) x).le_opNorm _).trans
        (mul_le_mul (bd o hr ht x hx l ls (by simpa using len))
          (stretch_bound hr ht hv) (norm_nonneg _) jp)

end Ricci5.Kummer.Forms.IndependentMarking
