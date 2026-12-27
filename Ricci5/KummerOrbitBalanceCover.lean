import Ricci5.KummerOrbitBalanceGap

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


variable {M : Labels → IndependentMarking} {A : Labels → Mat}
    {S : Set Labels} {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple}

def CommonCover (M : Labels → IndependentMarking) (S : Set Labels)
    (b : Resolved → ModeSite) : Prop :=
  (Set.range b).Finite ∧ ∀ y, y ∈ (b y).region ∧ ∀ u ∈ S, (b y).active (M u)

def GlobalSecants (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (S : Set Labels)
    (b : Resolved → ModeSite) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ u ∈ S, ∀ v ∈ S, dist v u < δ → ∀ w ∈ S, dist w u < δ →
    ∀ y j, ‖secantRow (b y) M A T j u v w ((b y).coord y)‖^2 ≤
      ε * secantWeight M T v w y

theorem EnergySecants.cover (en : EnergySecants M A T S)
    (sites : ∀ y : Resolved, ∃ b : ModeSite, y ∈ b.region ∧ ∀ u ∈ S, b.active (M u)) :
    ∃ b, CommonCover M S b ∧ GlobalSecants M A T S b := by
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
  intro ε ep
  choose δ dp bd using fun y j => en (f y) (act y) (closedBall 0 (r y))
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    (closedBall_subset_ball (d y).2) j ε ep
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ s, ∀ j, t < δ y j :=
    (eventually_all_finset s).mpr fun y _ => eventually_all.mpr fun j =>
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (dp y j))
  obtain ⟨t,tp,ht⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin) small).exists
  refine ⟨t,tp,?_⟩
  intro u hu v hv dv w hw dw y j
  have le := ht (g y) (hg y) j
  have z := bd (g y) j u hu v hv (dv.trans le) w hw (dw.trans le) ((b y).coord y)
    (ball_subset_closedBall (mem y).2)
  have e : (f (g y)).point ((b y).coord y) = y := (b y).point_coord (reg y)
  rw [e] at z
  exact z


def IntegratedSecants (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (S : Set Labels)
    (b : Resolved → ModeSite) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ u ∈ S, ∀ v ∈ S, dist v u < δ → ∀ w ∈ S, dist w u < δ →
    ∀ j, (∫⁻ y, ENNReal.ofReal
      (‖secantRow (b y) M A T j u v w ((b y).coord y)‖^2) ∂flatMeasure) ≤
        ENNReal.ofReal (ε * ‖w-v‖^2)

theorem GlobalSecants.integrated {b : Resolved → ModeSite} (q : GlobalSecants M A T S b)
    (en : EnergyLipschitz M T S) : IntegratedSecants M A T S b := by
  obtain ⟨D,dp,bd⟩ := en.secant_weight
  intro ε ep
  let c := ε / (D+1)
  have cp : 0 < c := by unfold c;positivity
  obtain ⟨δ,rp,h⟩ := q c cp
  refine ⟨δ,rp,?_⟩
  intro u hu v hv dv w hw dw j
  have a := h u hu v hv dv w hw dw
  have nn (y) : 0 ≤ c * secantWeight M T v w y := (sq_nonneg _).trans (a y j)
  obtain ⟨hi,l⟩ := bd v hv w hw
  refine (lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (a y j))).trans ?_
  rw [←ofReal_integral_eq_lintegral_ofReal (hi.const_mul c) (Eventually.of_forall nn),
    integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left l cp.le).trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) cp.le).trans_eq
    (div_mul_cancel₀ ε (by positivity : D+1 ≠ 0))

end Ricci5.Kummer.Forms.IndependentMarking
