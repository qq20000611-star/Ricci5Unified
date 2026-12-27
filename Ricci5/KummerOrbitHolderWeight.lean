import Ricci5.KummerOrbitHolderGraph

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


variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {S : Set Labels} {α : ℝ}

def gapField (M : Labels → IndependentMarking)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (v w : Labels) :=
  (M v).LimitGap (M w) (correctionOrbit T v) (correctionOrbit T w)

theorem BalanceFamily.gap_nonneg (bal : BalanceFamily M A P S)
    (row : ∀ u ∈ S, ∀ v ∈ S, RowBounded (M u) (correctionOrbit T v))
    {v w : Labels} (hv : v ∈ S) (hw : w ∈ S) (y : Resolved) :
    0 ≤ gapField M T v w y := by
  obtain ⟨_,_,r,_,_⟩ := bal.data v hv
  have a := row v hv v hv
  have d := row v hv w hw
  let F := (M v).atlas.frame y
  have e := tendsto_nhds_unique ((a.chord d).frames F).limit
    (orbitDiff_limit d.frames a.frames 1 1 F)
  rw [one_smul,one_smul] at e
  have n := (a.chord d).nonneg r y
  unfold gapField LimitGap atlasLimit
  rw [show (M w).atlas = (M v).atlas from (bal.atlas w).trans (bal.atlas v).symm,←e]
  exact n

theorem HolderResidual.weight (h : HolderResidual M A T S α) (bal : BalanceFamily M A P S)
    (row : ∀ u ∈ S, ∀ v ∈ S, RowBounded (M u) (correctionOrbit T v))
    (b : ModeSite) (act : ∀ u ∈ S, b.active (M u))
    (K : Set C2) (hk : IsCompact K) (co : Convex ℝ K) (sub : K ⊆ modeBall) (j : Fin 3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Ioc (0:ℝ) 1,
      ∀ u ∈ S, ∀ v ∈ S, dist v u ≤ r → ∀ w ∈ S, dist w u ≤ r → ∀ x ∈ K,
        ‖secantRow b M A T j u v w x‖^2 ≤ B * (r^α)^2 * secantWeight M T v w (b.point x) := by
  obtain ⟨D,_,bd⟩ := h b act K hk co sub j
  obtain ⟨C,cp,gap⟩ := bal.site_gap b act
  refine ⟨D^2*(1+C),by positivity,?_⟩
  intro r hr u hu v hv dv w hw dw x hx
  have le := gap v hv w hw _ _ (row v hv v hv).frames (row v hv w hw).frames x (sub hx)
  let G := gapField M T v w (b.point x)
  have nn : 0 ≤ G := bal.gap_nonneg row hv hw _
  change _ ≤ C * G at le
  have qn := sq_nonneg ‖w-v‖
  apply (pow_le_pow_left₀ (norm_nonneg _) (bd r hr u hu v hv dv w hw dw x hx) 2).trans
  rw [mul_pow,mul_pow,mul_right_comm (D^2) (1+C),mul_assoc (D^2 * (r^α)^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _ ≤ (1+C)*(‖w-v‖^2+G)
  rcases max_choice ‖w-v‖ ‖b.correction (correctionOrbit T w) x -
      b.correction (correctionOrbit T v) x‖ with e|e <;> rw [e] <;>
    nlinarith only [le,qn,nn,mul_nonneg qn cp,mul_nonneg nn cp]


def GlobalRate (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (S : Set Labels)
    (α : ℝ) (b : Resolved → ModeSite) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∀ u ∈ S, ∀ v ∈ S, dist v u ≤ r →
    ∀ w ∈ S, dist w u ≤ r → ∀ y j,
      ‖secantRow (b y) M A T j u v w ((b y).coord y)‖^2 ≤
        B * (r^α)^2 * secantWeight M T v w y

theorem HolderResidual.cover (h : HolderResidual M A T S α) (bal : BalanceFamily M A P S)
    (row : ∀ u ∈ S, ∀ v ∈ S, RowBounded (M u) (correctionOrbit T v))
    (sites : ∀ y : Resolved, ∃ b : ModeSite, y ∈ b.region ∧ ∀ u ∈ S, b.active (M u)) :
    ∃ b, CommonCover M S b ∧ GlobalRate M A T S α b := by
  choose f hf act using sites
  let r := fun y => (dist ((f y).coord y) 0 + 1/2)/2
  have d (y) : dist ((f y).coord y) 0 < r y ∧ r y < 1/2 := by
    have l : dist ((f y).coord y) 0 < 1/2 := (hf y).2
    unfold r
    constructor <;> linarith
  let U := fun y => (f y).i.chart.source ∩ (f y).coord ⁻¹' ball 0 (r y)
  have op (y) : IsOpen (U y) := (f y).i.chart.isOpen_inter_preimage
    (isOpen_ball.preimage (f y).back_continuous)
  have cov : (univ : Set Resolved) ⊆ ⋃ y, U y := fun y _ =>
    mem_iUnion.mpr ⟨y,(hf y).1,(d y).1⟩
  obtain ⟨s,sub⟩ := isCompact_univ.elim_finite_subcover U op cov
  choose g hg mem using fun y => mem_iUnion₂.mp (sub (mem_univ y))
  let b := f ∘ g
  have reg (y) : y ∈ (b y).region :=
    ⟨(mem y).1,(ball_subset_ball (d (g y)).2.le) (mem y).2⟩
  refine ⟨b,⟨(s.finite_toSet.image f).subset ?_,fun y => ⟨reg y,act (g y)⟩⟩,?_⟩
  · rintro _ ⟨y,rfl⟩
    exact ⟨g y,hg y,rfl⟩
  choose B bp bd using fun y j => h.weight bal row (f y) (act y) (closedBall 0 (r y))
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    (closedBall_subset_ball (d y).2) j
  have big : ∀ᶠ t : ℝ in atTop, ∀ y ∈ s, ∀ j, B y j ≤ t :=
    (eventually_all_finset s).mpr fun y _ => eventually_all.mpr fun j => eventually_ge_atTop _
  obtain ⟨L,lp,le⟩ := ((eventually_ge_atTop 0).and big).exists
  refine ⟨L,lp,?_⟩
  intro t ht u hu v hv dv w hw dw y j
  have z := bd (g y) j t ht u hu v hv dv w hw dw ((b y).coord y) (ball_subset_closedBall (mem y).2)
  have e : (f (g y)).point ((b y).coord y) = y := (b y).point_coord (reg y)
  rw [e] at z
  exact z.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le (g y) (hg y) j) (sq_nonneg _))
    (add_nonneg (sq_nonneg _) (bal.gap_nonneg row hv hw y)))

end Ricci5.Kummer.Forms.IndependentMarking
