import Ricci5.KummerOrbitRingReading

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

set_option synthInstance.maxHeartbeats 500000
local instance instRingGridTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R m D C d : ℝ} {p u : Labels} {σ : Tip → Bool}
    {z : ScaleChart m D} {i : Tip} {side : Bool} {s : Labels → ModeSlice P R}
    {S : Set Labels} {φ : Labels → Labels} {H : ℕ → ℝ}

theorem ring_interior {d : ℝ} (dp : 0 < d) (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R ∈ Ioo (0:ℝ) ε, ∀ (p : Labels), ‖p‖ ≤ C →
    ∀ {P} (s : Labels → ModeSlice P R) (σ : Tip → Bool),
    (∀ v ∈ ball (0:Labels) d, (s v).σ = σ ∧
      (s v).p = relativePeriod (R^8) p (preimageShift (R^8) p v)) →
    ∀ u ∈ ball (0:Labels) (d/8), ∀ i,
      p + preimageShift (R^8) p u ∈ ringFrame C (d/2) σ i := by
  obtain ⟨a,_,ap,_,f⟩ := forward_control (C:=C) dp
  obtain ⟨b,_,bp,_,g⟩ := shifts (C:=C) (show 0 < d/4 by positivity)
  refine ⟨min 1 (min a b),by positivity,?_⟩
  intro R hr p hp P s σ reg u hu i
  obtain ⟨lt,la,lb⟩ : R < 1 ∧ R < a ∧ R < b := by simpa only [lt_min_iff] using hr.2
  have al := pow_le_of_le_one hr.1.le lt.le (n:=8) (by decide)
  have ax := pow_pos hr.1 8
  have h (v) (hv : v ∈ ball (0:Labels) d) :
      (s v).M.Realizes (relativePeriod (R^8) p (preimageShift (R^8) p v)) σ := by
    have r := (s v).realises
    rwa [(reg v hv).1,(reg v hv).2] at r
  let M := fun v => (s (forwardShift (R^8) p v)).M
  have real (v) (hv : v ∈ ball (0:Labels) (d/2)) :
      (M v).Realizes (relativePeriod (R^8) p v) σ := by
    obtain ⟨m,_,_,e,_⟩ := f (R^8) ⟨ax,al.trans_lt la⟩ p hp v hv
    have w := h _ m
    rw [e] at w
    exact w
  have vu := (g (R^8) ⟨ax,al.trans_lt lb⟩ p hp u
    (by rwa [show d/4/2 = d/8 by ring])).1
  refine ⟨frameInterior_mem (half_pos dp) hr.1 hp real
    (by rwa [show d/2/2 = d/4 by ring]),?_⟩
  have e := (frame_realization hr.1 (h u (ball_subset_ball (by linarith : d/8 ≤ d) hu))).2
  change Quaternion.normSq (frameProfile σ _ i).1 = 1 ∧ -(1/2:ℝ) ≤ (frameProfile σ _ i).1.re
  rw [←e]
  exact ⟨((s u).M.tip i).unit,((s u).M.tip i).band⟩

def RingGridBound (s : Labels → ModeSlice P R) (S : Set Labels) (m D : ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ z : ScaleChart m D, z.a = R^8 → ∀ i side, z.i = .cap i side →
    ringSize D * z.a ≤ radiusAt z.a z.y →
    ∀ l u, ModeGrid S l u → ∀ x ∈ modeBall,
      ‖modeDelta l (fun v => z.site.alphaRead s i v x) u‖ ≤
        z.a^2 / radiusAt z.a z.y ^ 4 * B l.length

theorem ring_grid_bound (C : ℝ) {d : ℝ} (dp : 0 < d) (H : ℕ → ℝ) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
    ∀ {P R m D S} {s : Labels → ModeSlice P R} {σ : Tip → Bool} {p : Labels} {φ : Labels → Labels},
    IsOpen S → Convex ℝ S → (∀ v ∈ S, (s v).inBand m D) →
    (∀ v ∈ S, (s v).σ = σ ∧ (s v).p = relativePeriod (R^8) p (φ v)) →
    (∀ v ∈ S, ContDiffAt ℝ ∞ φ v ∧ ∀ n, ‖iteratedFDeriv ℝ n φ v‖ ≤ H n) →
    (∀ v ∈ S, ∀ i, p+φ v ∈ ringFrame C d σ i) → RingGridBound s S m D B := by
  obtain ⟨G,_,get⟩ := ringMode_bounds C dp
  let B := gridMax (frechetCompCost H G)
  have bp : ∀ n, 0 ≤ B n := gridMax_nonneg _
  refine ⟨B,bp,?_⟩
  intro P R m D S s σ p φ op cv band reg sm interior z za i side cap far l u grid x hx
  let A := z.a^2 / radiusAt z.a z.y ^ 4
  have ap : 0 ≤ A := by unfold A; positivity
  let F := fun v => z.site.alphaRead s i v x
  let Y := modeDelta l F u
  have goal : ‖fun _ : Fin 3 => Y‖ ≤ A * B l.length := by
    apply frame_norm_read (mul_nonneg ap (bp _))
    intro j v w hv hw
    let e := ringData z.a (radiusAt z.a z.y) v w (z.ringPoint x)
    let f := fun q : Labels => ringMode side σ i (p+q,e)
    have eq (q) (hq : q ∈ S) := (s q).ring_read (band q hq) (reg q hq).2
      (reg q hq).1 cap za far hx hv hw
    have g (q) (hq : q ∈ S) := get side σ i e (eq _ grid.base).1 p (φ q) (interior q hq i)
    have a (q) (hq : q ∈ S) : ContDiffAt ℝ ∞ (f ∘ φ) q :=
      (g q hq).1.comp q (sm q hq).1
    have k : ‖modeDelta l (f ∘ φ) u‖ ≤ B l.length := by
      apply modeDelta_bound op cv (fun q hq => (a q hq).contDiffWithinAt) (bp _) grid
      intro q hq t sh ht
      exact (grid_label_bound (a q hq) sh).trans ((frechet_comp_bound (sm q hq).1
        (g q hq).1 (sm q hq).2 (g q hq).2 t.length).trans (gridMax_le _ ht.le))
    let L := (modeEval v w).toLinearMap
    let T := A • LinearMap.id (R:=ℝ) (M:=ℝ)
    have ge : EqOn (L ∘ F) (T ∘ (f ∘ φ)) S := fun q hq => (eq q hq).2
    have h := grid.congr ge
    rw [modeDelta_linear,modeDelta_linear] at h
    change ‖L (modeDelta l F u)‖ ≤ A * B l.length
    change L (modeDelta l F u) = A * modeDelta l (f ∘ φ) u at h
    rw [h,norm_mul,Real.norm_of_nonneg ap]
    exact mul_le_mul_of_nonneg_left k ap
  exact (norm_le_pi_norm (fun _ : Fin 3 => Y) 0).trans goal

end Ricci5.Kummer.Forms.IndependentMarking
