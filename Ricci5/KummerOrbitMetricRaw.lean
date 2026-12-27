import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitMetricAxisShift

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



theorem raw_shift_jets (M : IndependentMarking) (A : Mat) (i : ChartIndex)
    (o : C2) (r t : ℝ) {G J : ℝ} (gp : 0 ≤ G) (jp : 0 ≤ J)
    (bound : ‖matrixAct A - ContinuousLinearMap.id ℝ ChartTriple‖ ≤ J)
    (bd : ∀ x ∈ modeBall, ∀ l : List C2, Short l → l.length ≤ 4 →
      ‖jetList l (M.scaledFrame i o r t) x‖ ≤ G) :
    JetSize 3 (M.scaledFrame i o r t - M.approximateTriple A i o r t) (J*G) := by
  let P := ContinuousLinearMap.id ℝ ChartTriple - matrixAct A
  have pb : ‖P‖ ≤ J := by unfold P;rw [norm_sub_rev (ContinuousLinearMap.id ℝ ChartTriple) (matrixAct A)];exact bound
  have eq : M.approximateTriple A i o r t = matrixAct A ∘ M.scaledFrame i o r t := by
    funext x j
    rw [approximateTriple,axis,←M.plane_value]
    simp only [markedPlane,tripleMap,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul]
    rfl
  rw [eq]
  change JetSize 3 (P ∘ M.scaledFrame i o r t) (J*G)
  have sm := M.scaledFrame_smooth i o r t
  apply jet_size_three (mul_nonneg jp gp) (fun x => P.contDiff.contDiffAt.comp x (sm x))
  intro x hx l hs hl
  rw [jet_linear l _ (sm x)]
  exact (P.le_opNorm _).trans (mul_le_mul pb (bd x hx l hs hl) (norm_nonneg _) jp)

def RawSpatial (M : IndependentMarking) (A : Mat) (a θ B D : ℝ)
    (u : ℕ → SmoothPotentialTriple) : Prop :=
  M.ScaleCover a θ fun y i o r t =>
    let U := M.scaledFrame i o r t
    let V := fun x j => M.localTriple A u i o r t j x
    SpatialBound (V-U) (B*a^(117/32:ℝ)/radiusAt a y^(5/4:ℝ)) ∧
    (∀ x ∈ modeBall, DefiniteFrame (U x) ∧ UnitWedge (V x)) ∧
    SpatialBound (metricGap V U) (D*a^(117/32:ℝ)/radiusAt a y^(5/4:ℝ))



theorem raw_spatial_estimate {B J : ℝ} (bp : 0 ≤ B) (jp : 0 ≤ J) (Z : ℝ) :
    ∃ P D δ : ℝ, 0 ≤ P ∧ 0 ≤ D ∧ 0 < δ ∧ ∀ R ∈ Ioo (0:ℝ) δ,
    ∀ (M : IndependentMarking) {A : Mat},
    (∀ y : Resolved, ‖matrixAct A - ContinuousLinearMap.id ℝ ChartTriple‖ ≤
      J*(R^8)^(117/32:ℝ)/radiusAt (R^8) y^(5/4:ℝ)) →
    ∀ {K q E H θ : ℝ} {u : ℕ → SmoothPotentialTriple},
    M.PointwiseSolution A (R^8) K q E H u →
    M.CapFrameBound (R^8) Z (1/64) → M.SpatialTriple A (R^8) θ B u →
    M.RawSpatial A (R^8) θ P D u := by
  obtain ⟨F,fp,win⟩ := flat_jets_size
  let G := max Z F
  have gp : 0 ≤ G := le_max_of_le_right fp
  let P := B+J*G
  have pp : 0 ≤ P := by unfold P;positivity
  obtain ⟨ε,L,ep,lp,comp⟩ := metric_jet_bound 3 gp
  obtain ⟨δ,dp,small⟩ := gain_small P 1 ep
  refine ⟨P,L*P,δ,pp,mul_nonneg lp.le pp,dp,?_⟩
  intro R hr M A bound K q E H θ u sol cap spatial y
  obtain ⟨i,inst,o,r,t,eq,rp,tp,dom,geom,reg⟩ := spatial y
  refine ⟨i,inst,o,r,t,eq,rp,tp,dom,geom,?_⟩
  let U := M.scaledFrame i o r t
  let V := fun x j => M.localTriple A u i o r t j x
  have gram (x) (hx : x ∈ modeBall) := sol.local_gram i o rp tp
    (dom (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx)))

  have bd : ∀ x ∈ modeBall, ∀ l : List C2, Short l → l.length ≤ 4 →
      ‖jetList l U x‖ ≤ G := by
    unfold U
    intro x hx l hs hl
    cases i with
    | window w =>
      obtain ⟨_,_,tr⟩ := geom
      subst t
      exact (win M w o rp x l).trans (le_max_right _ _)
    | cap b side =>
      obtain ⟨_,ho,hs',rr,tt⟩ := geom
      have a : o ∈ affineDomain := hs'.trans (by core_bound)
      let z : affineDomain := ⟨o,a⟩
      have yz : chartParam b side z = y :=
        ((ChartIndex.cap b side).chart_symm_param z).symm.trans eq
      have hx' := closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx)
      have k := cap b side z ho hs' x hx' l hs (by omega)
      rw [yz] at k
      rw [rr,tt]
      exact k.trans (le_max_left _ _)

  have ub := jet_size_three gp (M.scaledFrame_smooth i o r t) bd
  let w := fun c : ℝ => c*(R^8)^(117/32:ℝ)/radiusAt (R^8) y^(5/4:ℝ)
  have ap := pow_pos hr.1 8
  have wn (c : ℝ) (cp : 0 ≤ c) : 0 ≤ w c := by
    have pos := ap.trans_le (radius_lower ap y)
    unfold w
    positivity
  have de : w P ≤ ε := (scale_error_le ap pp y).trans (small R hr).1.le
  have er : SpatialBound (V-M.approximateTriple A i o r t) (w B) := reg
  have sh := M.raw_shift_jets A i o r t gp (wn J jp) (bound y) bd
  have jet : JetSize 3 (V-U) (w P) := by
    have a := er.jets.sub sh
    rw [sub_sub_sub_cancel_right,show w B + w J * G = w P by unfold w P;ring] at a
    exact a
  obtain ⟨good,est⟩ := comp i U V gram ub _ ⟨wn P pp,de⟩ jet
  refine ⟨jet.spatial (wn P pp),fun x hx => ⟨good x hx,unitWedge_of_gram i (gram x hx)⟩,?_⟩
  rw [mul_assoc L P,mul_div_assoc]
  exact est.spatial (mul_nonneg lp.le (wn P pp))

end Ricci5.Kummer.Forms.IndependentMarking
