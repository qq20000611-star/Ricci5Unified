import Ricci5.KummerOrbitSubzoom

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


def StrongRows (P : C2 → WedgeRows) (L : Set RowJetData) (W : ℝ) : Prop :=
  RowBounds (closedBall (0:C2) 2) L P W ∧
    ∀ x ∈ closedBall (0:C2) 2, ∀ c ∈ Icc (0:ℝ) 1, (P x,c • fderiv ℝ P x) ∈ L

def SmallSource (F : Fin 3 → C2 → Period) (D : ℝ) : Prop :=
  ∀ j x, x ∈ closedBall (0:C2) 2 → ContDiffAt ℝ ∞ (F j) x ∧
    ∀ l : List C2, Short l → l ≠ [] → l.length ≤ 8 → ‖jetList l (F j) x‖^2 ≤ D

def RegularPatch (M : IndependentMarking) (A : Mat) (L : Set RowJetData) (W D : ℝ)
    (i : ChartIndex) [Nonempty i.domain] (o : C2) (r t : ℝ) : Prop :=
  closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t ∧
  StrongRows (M.scaledRows i o r t) L W ∧ SmallSource (M.zoomSeed i o r t A) D

theorem subzoom_inside {x : C2} (hx : x ∈ closedBall (0:C2) (3/2)) :
    MapsTo (zoom x (1/4) (1/4)) (closedBall (0:C2) 2) (closedBall (0:C2) 2) := by
  intro y hy
  apply mem_closedBall_zero_iff.mpr
  change ‖x + (1/4:ℝ) • y‖ ≤ 2
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  linarith only [mem_closedBall_zero_iff.mp hx,mem_closedBall_zero_iff.mp hy]

theorem jet_shrink {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : C2 → E} (x y : C2) (l : List C2) (h : ContDiffAt ℝ ∞ B (zoom x (1/4) (1/4) y)) :
    ‖jetList l (B ∘ zoom x (1/4) (1/4)) y‖^2 ≤ ‖jetList l B (zoom x (1/4) (1/4) y)‖^2 := by
  rw [jet_zoom_at l x y _ h,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))) _

theorem StrongRows.shrink {P : C2 → WedgeRows} {L : Set RowJetData} {W : ℝ}
    (h : StrongRows P L W) {x : C2} (hx : x ∈ closedBall (0:C2) (3/2)) :
    StrongRows (P ∘ zoom x (1/4) (1/4)) L W := by
  let f := zoom x (1/4) (1/4)
  have sm (y) (hy : y ∈ closedBall (0:C2) 2) : ContDiffAt ℝ ∞ P (f y) := h.1.2.1 _ (subzoom_inside hx hy)
  have st (y) (hy : y ∈ closedBall (0:C2) 2) (c) (hc : c ∈ Icc (0:ℝ) 1) :
      ((P ∘ f) y,c • fderiv ℝ (P ∘ f) y) ∈ L := by
    have e : fderiv ℝ (P ∘ f) y = (1/4:ℝ) • fderiv ℝ P (f y) := by
      apply ContinuousLinearMap.ext
      intro v
      exact jet_zoom_at [v] x y _ (sm y hy) |>.trans (by simp [jetList,along,f])
    rw [e,smul_smul]
    exact h.2 _ (subzoom_inside hx hy) _ ⟨by linarith [hc.1],by linarith [hc.2]⟩
  refine ⟨⟨?_,fun y hy => (sm y hy).comp y (zoom_smooth x _ _).contDiffAt,?_⟩,st⟩
  · intro y hy
    simpa only [one_smul,rowJet,f] using st y hy 1 ⟨zero_le_one,le_rfl⟩
  intro l hs ne len y hy
  exact (jet_shrink x y l (sm y hy)).trans (h.1.2.2 l hs ne len _ (subzoom_inside hx hy))

theorem RegularPatch.shrink {M : IndependentMarking} {A : Mat} {L : Set RowJetData} {W D : ℝ}
    {i : ChartIndex} [Nonempty i.domain] {o : C2} {r t : ℝ}
    (p : M.RegularPatch A L W D i o r t) {x : C2} (hx : x ∈ closedBall (0:C2) (3/2)) :
    M.RegularPatch A L W D i (zoom o r t x) (r*(1/4)) (t*(1/4)) := by
  refine ⟨?_,?_,?_⟩
  · intro y hy
    apply Set.mem_preimage.mpr
    rw [zoom_nested]
    exact p.1 (subzoom_inside hx hy)
  · have e : M.scaledRows i (zoom o r t x) (r*(1/4)) (t*(1/4)) =
        M.scaledRows i o r t ∘ zoom x (1/4) (1/4) := by
      funext z
      simp only [scaledRows,Function.comp_apply,zoom_nested,mul_inv,
        lift_nested _ _ (by norm_num : (0:ℝ) < (1/4:ℝ)⁻¹)]
    rw [e]
    exact p.2.1.shrink hx
  intro j y hy
  have e : M.zoomSeed i (zoom o r t x) (r*(1/4)) (t*(1/4)) A j =
      M.zoomSeed i o r t A j ∘ zoom x (1/4) (1/4) := by
    funext z
    simp only [zoomSeed,Function.comp_apply,zoom_nested]
  rw [e]
  obtain ⟨sm,bd⟩ := p.2.2 j _ (subzoom_inside hx hy)
  exact ⟨sm.comp y (zoom_smooth x _ _).contDiffAt,
    fun l hs ne len => (jet_shrink x y l sm).trans (bd l hs ne len)⟩

end Ricci5.Kummer.Forms.IndependentMarking
