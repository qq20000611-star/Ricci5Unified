import Ricci5.KummerOrbitShellPower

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


def CapRows (M : IndependentMarking) (a : ℝ) (L : Set WedgeRows) (W θ : ℝ) : Prop :=
  ∀ y ∈ capZone, ∃ (b : Tip) (s : Bool) (q : affineDomain),
    chartParam b s q = y ∧ ‖q.val.1‖ ≤ 1 ∧ radiusSq q.val < (3*coreRadius/4)^2 ∧
    let P := M.scaledRows (.cap b s) q.val θ (θ*radiusAt a y^2)
    ∀ x ∈ closedBall (0:C2) 2, P x ∈ L ∧
      ∀ l : List C2, Short l → l ≠ [] → l.length ≤ 8 → ‖jetList l P x‖^2 ≤ W

def jetBall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Set E) (W : ℝ) : Set (E × (C2 →L[ℝ] E)) :=
  L ×ˢ closedBall (0 : C2 →L[ℝ] E) (Real.sqrt W)

theorem jetBall_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Set E} (hl : IsCompact L) (W : ℝ) :
    IsCompact (jetBall L W) :=
  hl.prod (isCompact_closedBall (0 : C2 →L[ℝ] E) (Real.sqrt W))

def rowEnvelope (L : Set WedgeRows) (W : ℝ) : Set RowJetData :=
  jetBall L W

theorem envelope_compact {L : Set WedgeRows} (hl : IsCompact L) (W : ℝ) :
    IsCompact (rowEnvelope L W) := by
  let _ := two_finite
  exact jetBall_compact hl W

theorem jetBall_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : C2 → E} {L : Set E} {W : ℝ}
    (bd : ∀ x ∈ closedBall (0:C2) 2, P x ∈ L ∧
      ∀ l : List C2, Short l → l ≠ [] → l.length ≤ 8 → ‖jetList l P x‖^2 ≤ W) :
    ∀ x ∈ closedBall (0:C2) 2, ∀ c ∈ Icc (0:ℝ) 1, (P x,c • fderiv ℝ P x) ∈ jetBall L W := by
  have le (x) (hx : x ∈ closedBall (0:C2) 2) : ‖fderiv ℝ P x‖ ≤ Real.sqrt W := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro v hv
    exact Real.le_sqrt_of_sq_le ((bd x hx).2 [v] (by simp [Short,hv]) (by simp) (by simp))
  intro x hx c hc
  refine ⟨(bd x hx).1,mem_closedBall_zero_iff.mpr ?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans (le x hx)

theorem strong_of_bounds {P : C2 → WedgeRows} {L : Set WedgeRows} {W : ℝ}
    (sm : ∀ x, ContDiffAt ℝ ∞ P x)
    (bd : ∀ x ∈ closedBall (0:C2) 2, P x ∈ L ∧
      ∀ l : List C2, Short l → l ≠ [] → l.length ≤ 8 → ‖jetList l P x‖^2 ≤ W) :
    StrongRows P (rowEnvelope L W) W := by
  have st := jetBall_bound bd
  refine ⟨⟨?_,fun x _ => sm x,fun l hs ne len x hx => (bd x hx).2 l hs ne len⟩,st⟩
  intro x hx
  have z := st x hx 1 ⟨zero_le_one,le_rfl⟩
  rw [one_smul] at z
  exact z

def CapSources (M : IndependentMarking) (A : Mat) (a V : ℝ) : Prop :=
  ∀ (b : Tip) (u : Bool) [Nonempty (ChartIndex.cap b u).domain] (q : affineDomain),
    radiusSq q.val < (3*coreRadius/4)^2 → ‖q.val.1‖ ≤ 1 → ∀ θ ∈ Ioc (0:ℝ) (1/64),
    let y := chartParam b u q
    SmallSource (M.zoomSeed (.cap b u) q.val θ (θ*radiusAt a y^2) A) (V*localError a y)

theorem CapSources.geometry {M : IndependentMarking} {A : Mat} {a W V θ : ℝ}
    {L : Set WedgeRows} (src : M.CapSources A a V) (ha : a ∈ Ioc (0:ℝ) coreRadius)
    (ht : θ ∈ Ioc (0:ℝ) (1/64)) (rows : M.CapRows a L W θ) :
    M.CapGeometry A a (rowEnvelope L (max W V)) (max W V) θ := by
  intro y hy
  obtain ⟨b,s,q,eq,hp,hs,bd⟩ := rows y hy
  subst y
  let : Nonempty (ChartIndex.cap b s).domain := ⟨q⟩
  refine ⟨b,s,q,this,rfl,hp,hs,(M.cap_zoom_active ha b s q hs hp ht).1,
    strong_of_bounds (M.scaledRows_smooth _ _ _ _) ?_,?_⟩
  · exact fun x hx => ⟨(bd x hx).1,fun l ls ne len =>
      ((bd x hx).2 l ls ne len).trans (le_max_left _ _)⟩
  intro j x hx
  obtain ⟨sm,jet⟩ := src b s q hs hp θ ht j x hx
  exact ⟨sm,fun l ls ne len => (jet l ls ne len).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (localError_size ha.1 _).1)⟩

end Ricci5.Kummer.Forms.IndependentMarking
