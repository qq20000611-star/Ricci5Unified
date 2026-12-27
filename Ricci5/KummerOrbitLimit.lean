import Ricci5.KummerOrbitSummability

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



theorem frame_gap_limit (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (u : ℕ → SmoothPotentialTriple) {q D : ℝ}
    (hq : 0 ≤ q) (sq : q < 1/16)
    (step : ∀ n, M.energyGap (u (n+1)) (u n) ≤ q^n * D) :
    ∀ᵐ y ∂flatMeasure, ∃ (X : Fin 3 → Two) (H : ℝ), 0 ≤ H ∧ ∀ i,
      Tendsto (fun n => frameExact (u n) (M.atlas.frame y) i) atTop (𝓝 (X i)) ∧
      ∀ n : ℕ, dist (frameExact (u n) (M.atlas.frame y) i) (X i) ≤ H / 2^n := by
  filter_upwards [M.weighted_gap_ae h u hq sq step] with y hy
  obtain ⟨B,bp,b⟩ := hy
  obtain ⟨C,cp,c⟩ := M.frame_coercivity h y
  let f (i) (n) := frameExact (u n) (M.atlas.frame y) i
  let H := 2 * Real.sqrt (C * B)
  have bd (i) (n : ℕ) : dist (f i n) (f i (n+1)) ≤ H / 2 / 2^n := by
    rw [dist_comm,dist_eq_norm,le_div_iff₀ (by positivity),show H/2 = Real.sqrt (C*B) by
      unfold H;ring]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,←pow_mul,mul_comm n, pow_mul,show (2:ℝ)^2 = 4 by norm_num]
    apply (mul_le_mul_of_nonneg_right (c (u (n+1)) (u n) i) (by positivity : (0:ℝ) ≤ 4^n)).trans
    rw [mul_assoc,mul_comm _ ((4:ℝ)^n)]
    exact mul_le_mul_of_nonneg_left (b n) cp.le
  have lim (i) := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (bd i))
  choose X hx using lim
  exact ⟨X,H,by unfold H;positivity,fun i =>
    ⟨hx i,dist_le_of_le_geometric_two_of_tendsto (bd i) (hx i)⟩⟩

def framePair {y : Resolved} (F : SurfaceFrame y) (U V : Two) :=
  formPfCross U V / (2 * Complex.normSq F.index.areaCoefficient)

theorem framePair_limit {y : Resolved} (F : SurfaceFrame y) {u v : ℕ → Two} {U V : Two}
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V)) :
    Tendsto (fun n => framePair F (u n) (v n)) atTop (𝓝 (framePair F U V)) :=
  (cross_continuous.continuousAt.tendsto.comp (hu.prodMk_nhds hv)).div_const _

def FrameSolution (M : IndependentMarking) (A : Mat) (y : Resolved) (X : Fin 3 → Two) : Prop :=
  let F := M.atlas.frame y
  let W := fun i => M.markedTest (axis (A i)) F.index F.parameter.val
  ∀ i j, framePair F (W i + X i) (W j + X j) = (1:Mat) i j ∧
    framePair F (X i) (W j) = framePair F (X j) (W i)

theorem frame_solution_of_limit (M : IndependentMarking) {A G : Mat} {g : GaugeMetric}
    (hn : A * G * Aᵀ = 1) (u : ℕ → SmoothPotentialTriple)
    (eq : ∀ n, M.SolvesBalanceStep g A (u n) (u (n+1)))
    {y : Resolved} {X : Fin 3 → Two}
    (hu : ∀ i, Tendsto (fun n => frameExact (u n) (M.atlas.frame y) i) atTop (𝓝 (X i))) :
    M.FrameSolution A y X := by
  unfold FrameSolution
  intro F W i j
  let f (n) := frameExact (u n) F
  have hs (k) : Tendsto (fun n => f (n+1) k) atTop (𝓝 (X k)) :=
    (hu k).comp (tendsto_add_atTop_nat 1)
  have hw (k) : Tendsto (fun _ : ℕ => W k) atTop (𝓝 (W k)) := tendsto_const_nhds
  constructor
  · have a := framePair_limit F ((hw i).add (hs i)) ((hw j).add (hs j))
    have b := (framePair_limit F (hs i) (hs j)).sub (framePair_limit F (hu i) (hu j))
    rw [sub_self] at b
    have l := b.add_const ((1:Mat) i j)
    rw [zero_add] at l
    apply tendsto_nhds_unique a
    apply l.congr
    intro n
    change M.quadraticRows (u (n+1)).val y i j - M.quadraticRows (u n).val y i j +
      (1:Mat) i j = M.correctedGram A (u (n+1)).val y i j
    rw [←Matrix.sub_apply,←(eq n).gram_residual hn,Matrix.sub_apply,sub_add_cancel]
  · apply tendsto_nhds_unique (framePair_limit F (hs i) (hw j))
    apply (framePair_limit F (hs j) (hw i)).congr
    intro n
    change M.linearRows A (u (n+1)).val y j i = M.linearRows A (u (n+1)).val y i j
    rw [(eq n).linear hn]
    exact congrFun (congrFun (M.gramForcing_symmetric A (u n).val y) i) j

end Ricci5.Kummer.Forms.IndependentMarking
