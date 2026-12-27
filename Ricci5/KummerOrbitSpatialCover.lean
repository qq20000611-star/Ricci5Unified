import Ricci5.KummerOrbitSpatialEnergy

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


/-- The chosen affine patches use a fixed slope radius and a normal radius
proportional to the square of the physical scale. -/
def ScaleCover (M : IndependentMarking) (a θ : ℝ)
    (P : Resolved → ChartIndex → C2 → ℝ → ℝ → Prop) : Prop :=
  ∀ y : Resolved, ∃ (i : ChartIndex) (_ : Nonempty i.domain) (o : C2) (r t : ℝ),
    i.chart.symm o = y ∧ 0 < r ∧ 0 < t ∧
    closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t ∧
    (match i with
      | .cap _ _ => y ∈ capZone ∧ ‖o.1‖ ≤ 1 ∧ radiusSq o < (3*coreRadius/4)^2 ∧
          r = 1/64 ∧ t = 1/64 * radiusAt a y^2
      | .window _ => y ∉ capZone ∧ r = θ * radiusAt a y ∧ t = r) ∧
    P y i o r t

def ScaledOrbit (M : IndependentMarking) (a θ J : ℝ) (u : ℕ → SmoothPotentialTriple) :=
  M.ScaleCover a θ fun y i o r t =>
    ∀ n : ℕ, SmoothWindow (chartTriple i o r t (u (n+1))) (J * localError a y)

theorem SmoothWindow.enlarge {B : C2 → ChartTriple} {D E : ℝ} (h : SmoothWindow B D)
    (he : D ≤ E) : SmoothWindow B E :=
  ⟨fun l s k j => (h.1 l s k j).trans he,fun l s k => (h.2 l s k).trans he⟩

theorem scaled_orbit (K : ℝ) {H L : ℝ} (hp : 0 ≤ H) (lp : 0 ≤ L) :
    ∃ θ J δ : ℝ, 0 < θ ∧ 0 ≤ J ∧ 0 < δ ∧ ∀ R ∈ Ioo (0:ℝ) δ,
    ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool}, M.Realizes p s →
    M.densityClose → ∀ {A : Mat}, A * intersection p * Aᵀ = 1 →
    ∀ {g : GaugeMetric} {T : SmoothPotentialTriple → SmoothPotentialTriple},
    (∀ b, M.SolvesBalanceStep g A b (T b)) →
    let a := R^8
    let u := fun n : ℕ => T^[n] originTriple
    (∀ n, M.WeightedEnergyBall a K (u n)) →
    M.CapOrbitJets u a (1/64) H →
    ∀ {q : ℝ}, q ∈ Icc (0:ℝ) 1 → M.PointwiseSolution A a K q (4*(L*R^60)) H u →
    M.ScaledOrbit a θ J u := by
  obtain ⟨θ,d,tp,dp,far⟩ := fixed_outer_windows
  obtain ⟨C,cp,win⟩ := window_regular_prefix
  obtain ⟨ε,ep,bd⟩ := win K
  let V := C*(4*(4*L))
  have vp : 0 ≤ V := by unfold V;positivity
  let J := max H (V/θ^4)
  refine ⟨θ,J,min d (min 1 ε),tp,hp.trans (le_max_left _ _),lt_min dp (lt_min one_pos ep),?_⟩
  intro R hr M p s h det A hn g T step a u stay cap q hq sol y
  obtain ⟨rd,small⟩ := lt_min_iff.mp hr.2
  have ap := pow_pos hr.1 8
  have rp := ap.trans_le (radius_lower ap y)
  have dn := (localError_size ap y).1
  by_cases hy : y ∈ capZone
  · obtain ⟨b,i,x,inst,eq,hx,hs,dom,reg⟩ := cap y hy
    refine ⟨.cap b i,inst,x.val,1/64,1/64*radiusAt a y^2,
      ((ChartIndex.cap b i).chart_symm_param x).trans eq,by norm_num,
      mul_pos (by norm_num) (pow_pos rp _),dom,⟨hy,hx,hs,rfl,rfl⟩,?_⟩
    exact fun n => (reg (n+1)).enlarge (mul_le_mul_of_nonneg_right (le_max_left _ _) dn)
  obtain ⟨low,w,inst,o,eq,dom⟩ := far R ⟨hr.1,rd⟩ M y hy
  let r := θ*radiusAt a y
  have pr : 0 < r := mul_pos tp rp
  refine ⟨.window w,inst,o,r,r,eq,pr,pr,dom,⟨hy,rfl,rfl⟩,?_⟩
  intro n
  have ae : a < ε := (pow_le_of_le_one hr.1.le (lt_min_iff.mp small).1.le
    (by decide : (8:ℕ) ≠ 0)).trans_lt (lt_min_iff.mp small).2
  have dp' : 0 ≤ 4*(L*R^60) := by positivity
  have e := bd a ⟨ap,ae⟩ M h det hn step (n+1) (fun j _ => stay j)
    _ (mul_nonneg (by norm_num) dp') (fun j _ => sol.orbit_gap h hq dp' j) w o pr dom
  apply e.enlarge
  rw [show C*(4*(4*(L*R^60))) = V * R^60 by unfold V;ring]
  exact (window_local_error hr.1 tp vp y low).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dn)

end Ricci5.Kummer.Forms.IndependentMarking
