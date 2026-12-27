import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitDefectProjection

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
local instance instProjectionControlTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R : ℝ} (s t : ModeSlice P R)

def ModeSlice.cutDifference (a : ℝ) (b : Tip) :=
  a • (s.M.comparisonField b - t.M.comparisonField b)

theorem ModeSlice.cut_null (a : ℝ) (b : Tip) :
    let X := s.cutDifference t a b
    t.M.vanishingPair X X := by
  have h (u v : ModeSlice P R) :
      t.M.representsPair (u.M.comparisonField b) (v.M.comparisonField b) (-1/2) := by
    simpa only [ite_true] using (comparison_mixed (u.same_atlas v) (u.shell b)
      (v.shell b)).change_atlas (u.same_atlas t)
  let Y := s.M.comparisonField b - t.M.comparisonField b
  have j : t.M.representsPair Y Y 0 := by
    simpa only [sub_self] using! ((h s s).sub_left (h t s)).symm.sub_left
      ((h s t).sub_left (h t t)).symm
  have e : t.M.modePairing (s.cutDifference t a b) (s.cutDifference t a b) =
      fun y => a * (a * t.M.modePairing Y Y y) := by
    funext y
    change framePair (t.M.atlas.frame y) (a • Y y) (a • Y y) = _
    rw [framePair_smul,framePair_swap,framePair_smul]
    rfl
  dsimp only [vanishingPair]
  rw [e]
  exact ⟨(j.1.const_mul _).const_mul _,by rw [integral_const_mul,integral_const_mul,j.2,mul_zero,mul_zero]⟩

def ModeSlice.orbitForm (j : Fin 3) (y : Resolved) := orbitLimit s.seq (s.M.atlas.frame y) j

def ModeSlice.orbitRows (X : Resolved → Two) (y : Resolved) : Period :=
  fun j => framePair (s.M.atlas.frame y) (X y) (s.orbitForm j y)

def ModeSlice.orbitChange (a : ℝ) (X : Resolved → Two) (y : Resolved) : Period :=
  fun j => framePair (s.M.atlas.frame y) (X y) ((a • (s.orbitForm j - t.orbitForm j)) y)

theorem ModeSlice.orbit_identity (a : ℝ) (b : Tip) (y : Resolved) :
    a • (s.orbitProjection b y - t.orbitProjection b y) =
      t.orbitRows (s.cutDifference t a b) y + s.orbitChange t a (s.M.comparisonField b) y := by
  funext j
  let F := s.M.atlas.frame y
  let G := t.M.atlas.frame y
  have e : F = G := by unfold F G; rw [s.same_atlas t]
  let U := s.M.comparisonField b y
  let V := t.M.comparisonField b y
  change a * (framePair F U (s.orbitForm j y) - framePair G V (t.orbitForm j y)) =
    framePair G (a • (U-V)) (t.orbitForm j y) +
    framePair F U (a • (s.orbitForm j y - t.orbitForm j y))
  rw [e,framePair_smul,framePair_sub,framePair_swap _ U (a • _),framePair_smul,framePair_sub,
    framePair_swap _ (s.orbitForm j y),framePair_swap _ (t.orbitForm j y)]
  ring

theorem ModeSlice.orbit_control (X : Resolved → Two) (y : Resolved) :
    rowSquare (s.orbitRows X y) ≤ s.energy X y * (s.K * gain (R^8))^2 := by
  have cv : AllFrames s.seq := fun F => s.sol.convergence F
  apply le_trans _ (mul_le_mul_of_nonneg_left (s.sol.frame_gain s.pos y) (s.energy_nonneg X y))
  have hf := s.M.atlas.frame_active y
  rw [rowSquare,dotProduct,←cv.formEnergy_sum s.realises hf,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [←sq]
  exact formEnergy_cauchy s.realises hf _ _


theorem ModeSlice.cut_rows (a : ℝ) (b : Tip) (y : Resolved) :
    t.rows (s.cutDifference t a b) y =
      a • (s.projection b y - t.projection b y) + t.mixedRows s a (s.M.comparisonField b) y := by
  funext j
  let F := s.M.atlas.frame y
  let G := t.M.atlas.frame y
  have e : F = G := by unfold F G; rw [s.same_atlas t]
  let U := s.M.comparisonField b y
  let V := t.M.comparisonField b y
  have i : s.projection b y j = framePair F U (s.triple j y) :=
    (s.sol.comparison_transfer b y j).symm
  have k : t.projection b y j = framePair G V (t.triple j y) :=
    (t.sol.comparison_transfer b y j).symm
  change framePair G (a • (U-V)) (t.triple j y) =
    a * (s.projection b y j - t.projection b y j) +
    framePair F U (a • (t.triple j y - s.triple j y))
  rw [i,k,e,framePair_smul,framePair_sub,framePair_swap _ U (a • _),framePair_smul,framePair_sub,
    framePair_swap _ (s.triple j y),framePair_swap _ (t.triple j y)]
  ring

theorem ModeSlice.cut_energy (a : ℝ) (b : Tip) (y : Resolved) :
    let X := s.cutDifference t a b
    7 * t.energy X y + 8 * t.M.modePairing X X y ≤
      128 * (s.projectionCost t a b y + s.M.comparisonEnergy b y * t.tripleCost s a y) := by
  intro X
  have h : 7 * t.energy X y + 8 * t.M.modePairing X X y ≤ 64 * rowSquare (t.rows X y) :=
    t.sol.form_coercive t.pos t.realises t.det t.normed t.small y (X y)
  apply h.trans
  unfold X
  rw [s.cut_rows]
  have z := t.mixed_bound s a (s.M.comparisonField b) y
  rw [energy,s.M.comparisonField_energy] at z
  unfold projectionCost
  linarith only [z,rowSquare_add (a • (s.projection b y - t.projection b y))
    (t.mixedRows s a (s.M.comparisonField b) y)]

def ModeSlice.markedCost (a : ℝ) (b : Tip) (y : Resolved) :=
  rowSquare (a • (s.markedProjection b y - t.markedProjection b y))

theorem ModeSlice.projection_pointwise (a : ℝ) (b : Tip) (y : Resolved) :
    s.projectionCost t a b y ≤ 2 * s.markedCost t a b y +
      4 * (t.energy (s.cutDifference t a b) y * (t.K * gain (R^8))^2) +
      4 * rowSquare (s.orbitChange t a (s.M.comparisonField b) y) := by
  let X := s.cutDifference t a b
  let U := a • (s.markedProjection b y - t.markedProjection b y)
  let V := t.orbitRows X y
  let W := s.orbitChange t a (s.M.comparisonField b) y
  have eq : a • (s.projection b y - t.projection b y) = U + (V+W) := by
    rw [s.projection_split,t.projection_split,add_sub_add_comm,smul_add,s.orbit_identity]
  unfold projectionCost
  rw [eq]
  change _ ≤ 2 * rowSquare U + 4 * (t.energy X y * _) + 4 * rowSquare W
  linarith only [rowSquare_add U (V+W),rowSquare_add V W,t.orbit_control X y]


/-- Absorb the projection term before integration, keeping the signed
intersection density with constant coefficient. -/
theorem projection_absorption {E I Z A P M X B C G L : ℝ}
    (ep : 0 ≤ P) (zp : 0 ≤ Z) (bp : 0 ≤ B)
    (small : G ≤ 1/256) (gp : 0 ≤ G) (gl : G ≤ L*A)
    (cut : 7*E + 8*I ≤ 128*(P + Z*B))
    (proj : P ≤ 2*M + 4*(E*G) + 4*(C*A*Z)) (mk : M ≤ X*A) :
    5*P ≤ 14*X*A + (28*C+512*B*L)*A*Z - 32*G*I := by
  linarith only [proj,mk,mul_le_mul_of_nonneg_left cut gp,
    mul_le_mul_of_nonneg_right small ep,mul_le_mul_of_nonneg_right gl (mul_nonneg bp zp)]

theorem ModeSlice.projection_majorant {B C L J a : ℝ} (b : Tip) (y : Resolved)
    (bp : 0 ≤ B) (small : (t.K * gain (R^8))^2 ≤ 1/256)
    (gl : (t.K * gain (R^8))^2 ≤ L*(R^8)^4)
    (cost : t.tripleCost s a y ≤ B)
    (orbit : rowSquare (s.orbitChange t a (s.M.comparisonField b) y) ≤
      C * (R^8)^4 * s.M.comparisonEnergy b y)
    (mark : s.markedCost t a b y ≤ J * (R^8)^4) :
    let V := s.cutDifference t a b
    5 * s.projectionCost t a b y ≤ 14*J*(R^8)^4 +
      (28*C+512*B*L)*(R^8)^4*s.M.comparisonEnergy b y -
      32*(t.K * gain (R^8))^2 * t.M.modePairing V V y := by
  intro V
  have zp := comparisonEnergy_nonneg s.realises b y
  have p : 0 ≤ s.projectionCost t a b y := by unfold projectionCost rowSquare dotProduct; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  apply projection_absorption (E:=t.energy V y) p zp bp small (sq_nonneg _) gl _ _ mark
  · exact (s.cut_energy t a b y).trans (by gcongr)
  · exact (s.projection_pointwise t a b y).trans (by gcongr)


def cutMassLimit := 12 * (collarCost / (2 * Real.pi))^2 + 1/2

theorem ModeSlice.cut_mass (b : Tip) :
    Integrable (s.M.comparisonEnergy b) flatMeasure ∧
      (∫ y, s.M.comparisonEnergy b y ∂flatMeasure) ≤ cutMassLimit := by
  obtain ⟨i,bd⟩ := comparisonEnergy_mass s.realises s.det (s.shell b) (s.realises b).2.2.1
  let P := (s.M.tip b).scale
  have le : P.S ≤ 1 := by have := P.fit; linarith only [this,core_sq_le]
  have a : P.a ≤ 1 := (s.realises b).2.2.1 ▸ pow_le_one₀ P.hS.le le
  have cp := collarCost_pos
  have c : s.M.comparisonSize b ≤ collarCost / (2*Real.pi) :=
    mul_le_of_le_one_left (by positivity) (pow_le_one₀ P.ha.le a)
  have n : 0 ≤ s.M.comparisonSize b := by unfold comparisonSize;positivity
  refine ⟨i,bd.trans ?_⟩
  unfold cutMassLimit
  gcongr

def projectionLimit (B C L J : ℝ) :=
  (14*J + (28*C + 512*B*L)*cutMassLimit)/5

theorem ModeSlice.projection_integral {B C L J a : ℝ} (b : Tip)
    (bp : 0 ≤ B) (cp : 0 ≤ C) (lp : 0 ≤ L)
    (small : (t.K * gain (R^8))^2 ≤ 1/256)
    (gl : (t.K * gain (R^8))^2 ≤ L*(R^8)^4)
    (cost : ∀ y, t.tripleCost s a y ≤ B)
    (orbit : ∀ y, rowSquare (s.orbitChange t a (s.M.comparisonField b) y) ≤
      C * (R^8)^4 * s.M.comparisonEnergy b y)
    (mark : ∀ y, s.markedCost t a b y ≤ J * (R^8)^4) :
    (∫ y, s.projectionCost t a b y ∂flatMeasure) ≤ projectionLimit B C L J * (R^8)^4 := by
  obtain ⟨i,v⟩ := s.cut_mass b
  have j := s.cut_null t a b
  have q := i.const_mul ((28*C+512*B*L)*(R^8)^4)
  have k := integrable_const (μ:=flatMeasure) (14*J*(R^8)^4)
  have l := j.1.const_mul (32*(t.K*gain (R^8))^2)
  have e := integral_mono ((s.projection_integrable t a b).const_mul 5) ((k.add q).sub l)
    (fun y => s.projection_majorant t b y bp small gl (cost y) (orbit y) (mark y))
  rw [integral_sub' (k.add q) l,integral_add' k q] at e
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul,j.2,mul_zero,sub_zero] at e
  unfold projectionLimit
  linarith only [e,mul_le_mul_of_nonneg_left v
    (show 0 ≤ (28*C+512*B*L)*(R^8)^4 by positivity)]

end Ricci5.Kummer.Forms.IndependentMarking
