import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitCapGeometry

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 250000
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

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem cap_exclusion {L : Set RowJetData} (hl : IsCompact L)
    (kn : ∀ z ∈ L, negativeKernel z.1) {W J θ : ℝ} (wp : 0 ≤ W) (jp : 0 ≤ J)
    (th : θ ∈ Ioc (0:ℝ) (1/64)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, ∃ d : ℝ, 0 < d ∧ ∀ a ∈ Ioo (0:ℝ) d,
    ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool}, M.Realizes p s →
    M.densityClose → ∀ {A : Mat}, A * intersection p * Aᵀ = 1 →
    ∀ {g : GaugeMetric} {T : SmoothPotentialTriple → SmoothPotentialTriple},
    (∀ b, M.SolvesBalanceStep g A b (T b)) →
    ∀ N : ℕ, (∀ j < N, M.WeightedEnergyBall a k (T^[j] originTriple)) →
    (∀ j ≤ N, M.criticalEnergy a (T^[j] originTriple) ≤ J*(errorSize a)^2) →
    M.CapGeometry A a L W θ →
    ∀ y ∈ capZone, M.peakValue a (T^[N] originTriple) y ≤ C*(errorSize a)^2 := by
  obtain ⟨V,bound⟩ := rowJet_norm_bound hl
  obtain ⟨F,fp,cmp⟩ := cap_density V
  obtain ⟨H,hp,est⟩ := patch_prefix hl kn wp
  have tp := th.1
  let U := 8*J/θ^4
  have up : 0 ≤ U := by unfold U;positivity
  refine ⟨F*(H*(W+U)),by positivity,?_⟩
  intro k
  obtain ⟨d,dp,bd⟩ := est k
  refine ⟨min d coreRadius,lt_min dp (by core_bound),?_⟩
  intro a ha M p s h det A hn g T sol N prev mass geom y hy
  obtain ⟨b,side,q,inst,eq,hq,hs,reg⟩ := geom y hy
  subst y
  let y := chartParam b side q
  let i := ChartIndex.cap b side
  let t := θ * radiusAt a y^2
  have ap := ha.1
  have rp : 0 < radiusAt a y := ap.trans_le (radius_lower ap y)
  have tp' : 0 < t := mul_pos tp (pow_pos rp _)
  obtain ⟨dn,du,de⟩ := localError_size ap y
  obtain ⟨ad,ac⟩ := lt_min_iff.mp ha.2
  have step := bd a ⟨ap,ad⟩ M h det hn sol N prev i q.val tp tp'
    (mul_nonneg wp dn) (mul_le_mul_of_nonneg_left du wp) (mul_nonneg up dn) reg
    (fun j hj => M.cap_mass_input h ⟨ap,ac.le⟩ b side q hs hq th (mass j hj))
  have pb : ‖M.scaledRows i q.val θ t 0‖ ≤ V :=
    bound (rowJet (M.scaledRows i q.val θ t) 0) (reg.2.1.1.1 (mem_closedBall_self (by norm_num : (0:ℝ) ≤ 2)))
  have z := (cmp M h det b side q tp tp' reg.1 pb (T^[N] originTriple)).trans
    (mul_le_mul_of_nonneg_left (step.2 [] (by simp [Short]) (by simp)) fp.le)
  refine (mul_le_mul_of_nonneg_left z (sq_nonneg (physicalWeight a y))).trans_eq ?_
  change physicalWeight a y^2 * (F * (H * (W*localError a y + U*localError a y))) = _
  linear_combination F*H*(W+U)*de

theorem critical_origin_le (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {a : ℝ} (ap : 0 < a) : M.criticalEnergy a originTriple ≤ 0 := by
  apply integral_nonpos
  intro y
  have z := (M.origin_ball h a 0).uniform h ap y
  simp only [zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at z
  exact mul_nonpos_of_nonneg_of_nonpos (criticalWeight_pos ap y).le z

end Ricci5.Kummer.Forms.IndependentMarking
