import Ricci5.KummerOrbitDefectRatio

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
local instance instDefectProjectionTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R : ℝ} (s : ModeSlice P R)

/-- The component of the comparison projection contributed by the marked
background, before the orbit correction. -/
def ModeSlice.markedProjection (b : Tip) (y : Resolved) : Period :=
  let F := s.M.collarAtlas.atlas.frame y
  fun j => framePair F (s.M.collarAtlas.atFrame (s.M.comparisonTest b) y)
    (s.M.markedTest (axis (s.A j)) F.index F.parameter.val)

def ModeSlice.orbitProjection (b : Tip) (y : Resolved) : Period :=
  let F := s.M.atlas.frame y
  fun j => framePair F (s.M.comparisonField b y) (orbitLimit s.seq F j)

theorem ModeSlice.marked_transfer (b : Tip) (y : Resolved) (j : Fin 3) :
    let F := s.M.atlas.frame y
    framePair F (s.M.comparisonField b y) (s.M.markedTest (axis (s.A j)) F.index F.parameter.val) =
      s.markedProjection b y j :=
  congrFun (comparison_regular_pair (s.M.marked_regular (e:=axis (s.A j)) rfl) b) y

theorem ModeSlice.projection_split (b : Tip) (y : Resolved) :
    s.projection b y = s.markedProjection b y + s.orbitProjection b y := by
  funext j
  let F := s.M.atlas.frame y
  change s.M.comparisonProjection b s.A s.seq j y =
    s.markedProjection b y j + framePair F (s.M.comparisonField b y) (orbitLimit s.seq F j)
  rw [←s.sol.comparison_transfer,←s.marked_transfer b y j,limitTriple,
    framePair_swap,framePair_add,framePair_swap,framePair_swap _ (orbitLimit _ _ _)]

def ModeSlice.Calibrated (ξ : Labels) : Prop := ∀ b j, s.A j ⬝ᵥ s.p b = ξ b j

def ModeSlice.markedAt (b : Tip) (j : Fin 3) (i : ChartIndex) (x : C2) :=
  formPfCross (s.M.comparisonTest b i x) (s.M.markedTest (axis (s.A j)) i x) /
    (2 * Complex.normSq i.areaCoefficient)

theorem ModeSlice.marked_cap {ξ : Labels} (h : s.Calibrated ξ)
    (b : Tip) (j : Fin 3) (side : Bool) (x : C2) :
    s.markedAt b j (.cap b side) x =
      ξ b j * axisDefect (s.M.tip b).scale modeShell x / (2 * Real.pi^2) := by
  have e (k) := (s.M.period b false k).symm.trans ((s.realises b).2.2.2 false k)
  have t : coneAxis (s.M.tip b) (axis (s.A j)) *
      (Real.pi*(s.M.tip b).scale.a^2) = ξ b j := by
    rw [←h b j,coneAxis,axis_coord,Finset.sum_mul,dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc,e]
  have co : Complex.normSq (ChartIndex.cap b side).areaCoefficient = 1/4 := by
    cases side <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
  rw [markedAt,cross_commute,comparison_cross (s.shell b),co,←t,coneAxis]
  field_simp

theorem ModeSlice.marked_other (b : Tip) (j : Fin 3) (i : ChartIndex) (x : C2)
    (h : ∀ side, i ≠ .cap b side) : s.markedAt b j i x = 0 := by
  have e : s.M.comparisonTest b i x = 0 := by
    cases i with
    | window => rfl
    | cap c side =>
      have ne : c ≠ b := by rintro rfl; exact h side rfl
      simp [comparisonTest,fixedTest,ne]
  rw [markedAt,e,cross_commute,cross_zero_right,zero_div]


variable {s} {t : ModeSlice P R} {m D H C : ℝ}

theorem ModeSlice.marked_same_chart (s t : ModeSlice P R) (b : Tip) (j : Fin 3) (y : Resolved) :
    ∃ (i : ChartIndex) (x : C2), s.markedProjection b y j = s.markedAt b j i x ∧
      t.markedProjection b y j = t.markedAt b j i x := by
  let F := t.M.collarAtlas.atlas.frame y
  refine ⟨F.index,F.parameter.val,?_,rfl⟩
  unfold markedProjection atFrame
  rw [collar_change (s.same_atlas t)]
  rfl

theorem marked_projection_bound (mp : 0 < m) (D : ℝ) (hp : 0 ≤ H) (cp : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {P R} {s t : ModeSlice P R} {p u v : Labels},
      s.inBand m D → t.inBand m D →
      s.Calibrated (relativePeriod (R^8) p u) → t.Calibrated (relativePeriod (R^8) p v) →
      ‖s.p - t.p‖ ≤ H * ‖u-v‖ * (R^8)^2 → ‖p+v‖ ≤ C →
      ∀ b y j, |s.markedProjection b y j - t.markedProjection b y j| ≤
        K * ‖u-v‖ * (R^8)^2 := by
  obtain ⟨L,lp,bd⟩ := axisDefect_relative
  let A := 2/(Real.pi*m^2)
  have ap : 0 ≤ A := by unfold A; positivity
  let K := (L+C*(3*L*A*H))/(2*Real.pi^2)
  have kp : 0 ≤ K := by unfold K; positivity
  refine ⟨K,kp,?_⟩
  intro P R s t p u v hs ht a b d vc i y j
  obtain ⟨k,x,e,f⟩ := s.marked_same_chart t i j y
  rw [e,f]
  by_cases z : ∃ side, k = .cap i side
  case neg =>
    have ne := not_exists.mp z
    rw [s.marked_other _ _ _ _ ne,t.marked_other _ _ _ _ ne,sub_self,abs_zero]
    positivity
  obtain ⟨side,rfl⟩ := z
  rw [s.marked_cap a,t.marked_cap b,←sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi^2)]
  have rev : ‖t.p - s.p‖ ≤ H * ‖u-v‖ * (R^8)^2 := by rwa [norm_sub_rev]
  have dg : 0 ≤ H * ‖u-v‖ := by positivity
  obtain ⟨g,l⟩ := bd (s.M.tip i).scale (t.M.tip i).scale
    (s.realises i).2.2.1 (t.realises i).2.2.1 (s.shell i) (t.shell i)
    (A * (H * ‖u-v‖)) (by positivity) (ModeSlice.shell_relative mp ht dg d i)
      (ModeSlice.shell_relative mp hs dg rev i) x
  have diff : |relativePeriod (R^8) p u i j - relativePeriod (R^8) p v i j| ≤
      (R^8)^2 * ‖u-v‖ := by
    simp only [relativePeriod,Pi.smul_apply,Pi.add_apply,smul_eq_mul,←mul_sub,
      add_sub_add_left_eq_sub,abs_mul,abs_of_nonneg (sq_nonneg (R^8))]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm ((u-v) i) j).trans
      (norm_le_pi_norm _ i)) (sq_nonneg _)
  have mag : |relativePeriod (R^8) p v i j| ≤ (R^8)^2*C := by
    rw [relativePeriod,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm ((p+v) i) j).trans
      ((norm_le_pi_norm _ i).trans vc)) (sq_nonneg _)
  have split (x y z w : ℝ) : x*z - y*w = (x-y)*z + y*(z-w) := by ring
  rw [split]
  apply (div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)).trans
  rw [abs_mul,abs_mul]
  exact (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul diff g (abs_nonneg _) (by positivity))
    (mul_le_mul mag l (abs_nonneg _) (by positivity))) (by positivity)).trans_eq (by unfold K;ring)

end Ricci5.Kummer.Forms.IndependentMarking
