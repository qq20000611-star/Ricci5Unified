import Ricci5.KummerOrbitCoreIdentification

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
local instance instModeChangeTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M N : IndependentMarking} {U V W : Resolved → Two} {r t : ℝ} {b c : Tip}

theorem framePair_smul {y : Resolved} (F : SurfaceFrame y) (a : ℝ) (B C : Two) :
    framePair F (a • B) C = a * framePair F B C := by
  simp only [framePair,formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  ring

theorem representsPair.symm (h : M.representsPair U V r) : M.representsPair V U r := by
  have e : M.modePairing V U = M.modePairing U V := funext fun _ => framePair_swap _ _ _
  unfold representsPair
  rw [e]
  exact h

theorem representsPair.add_left (h : M.representsPair U W r) (k : M.representsPair V W t) :
    M.representsPair (U+V) W (r+t) := by
  have e : M.modePairing (U+V) W = M.modePairing U W + M.modePairing V W :=
    funext fun _ => framePair_add _ _ _ _
  unfold representsPair
  rw [e]
  exact ⟨h.1.add k.1,by rw [integral_add' h.1 k.1,h.2,k.2]⟩

theorem representsPair.sub_left (h : M.representsPair U W r) (k : M.representsPair V W t) :
    M.representsPair (U-V) W (r-t) := by
  have e : M.modePairing (U-V) W = M.modePairing U W - M.modePairing V W :=
    funext fun _ => framePair_sub _ _ _ _
  unfold representsPair
  rw [e]
  refine ⟨h.1.sub k.1,?_⟩
  simp only [Pi.sub_apply, integral_sub h.1 k.1,h.2,k.2]

theorem representsPair.change_atlas (ha : M.atlas = N.atlas) (h : M.representsPair U V r) :
    N.representsPair U V r := by
  unfold representsPair modePairing at *
  rwa [←ha]

theorem LocalModeField.change_atlas (ha : M.atlas = N.atlas) (h : M.LocalModeField U) :
    N.LocalModeField U := by
  rcases M with ⟨m,A,l⟩
  rcases N with ⟨n,B,k⟩
  change A = B at ha
  subst B
  exact h

theorem ClosedProbe.change_atlas {B : WedgeTest} (ha : M.atlas = N.atlas) (h : M.ClosedProbe B) :
    N.ClosedProbe B := by
  rcases M with ⟨m,A,l⟩
  rcases N with ⟨n,D,k⟩
  change A = D at ha
  subst D
  exact ⟨⟨h.1.smooth,h.1.natural⟩,h.2⟩

theorem weakOrthogonal.change_atlas {B : WedgeTest} (ha : M.atlas = N.atlas)
    (h : M.weakOrthogonal U B) : N.weakOrthogonal U B := by
  unfold weakOrthogonal at *
  rwa [←ha]

theorem comparison_change (ha : M.atlas = N.atlas) (b : Tip) :
    M.comparisonField b = fun y => N.collarAtlas.framePull (N.atlas.frame y)
      (N.collarAtlas.atFrame (M.comparisonTest b) y) := by
  rcases M with ⟨m,A,l⟩
  rcases N with ⟨n,D,k⟩
  change A = D at ha
  subst D
  rfl


theorem collar_change (ha : M.atlas = N.atlas) : M.collarAtlas.atlas = N.collarAtlas.atlas :=
  congrArg largerShell ha

theorem atFrame_change (ha : M.atlas = N.atlas) (B : WedgeTest) :
    M.atFrame B = N.atFrame B := by
  unfold atFrame
  rw [ha]

theorem seed_probe (M : IndependentMarking) (b : Tip) : M.ClosedProbe (M.exceptionalSeed b) :=
  ⟨M.exceptional_regular b,fun _ => congrFun (M.exceptional_closed b _).2 _⟩

theorem comparison_mixed (ha : M.atlas = N.atlas)
    (hs : (M.tip b).scale.S < modeShell) (ht : (N.tip c).scale.S < modeShell) :
    M.representsPair (M.comparisonField b) (N.comparisonField c) (if c = b then -1/2 else 0) := by
  have e : M.modePairing (M.comparisonField b) (N.comparisonField c) =
      M.collarAtlas.modePairing (M.collarAtlas.atFrame (M.comparisonTest b))
        (M.collarAtlas.atFrame (N.comparisonTest c)) :=
    funext fun y => M.collar_transfer b y _ _ (congrFun (comparison_change ha.symm c) y).symm
  have a := comparison_dual hs ((comparison_probe ht).change_atlas (collar_change ha.symm))
  unfold comparisonTest at a
  rw [(fixedTest_period (collar_admissible ht) c b false).2] at a
  unfold representsPair
  rw [e]
  by_cases h : c = b
  · subst c
    simpa only [ite_true,mul_one] using! a.symm
  · simpa only [ite_eq_right h,ite_eq_right (Ne.symm h),mul_zero] using! a.symm

theorem comparison_seed_mixed (ha : M.atlas = N.atlas)
    (hs : (M.tip b).scale.S < modeShell) (c : Tip) :
    N.representsPair (M.comparisonField b) (N.seedField c) (if c = b then -1/2 else 0) := by
  have a := ((comparison_probe hs).change_atlas (collar_change ha)).seed_dual c
  unfold comparisonTest at a
  rw [(fixedTest_period (collar_admissible hs) b c false).2] at a
  have l := a.change_atlas (collar_change ha.symm)
  unfold seedField at l
  rw [atFrame_change (collar_change ha.symm),atFrame_change (collar_change ha.symm)] at l
  apply representsPair.change_atlas ha
  unfold seedField representsPair
  rw [atFrame_change ha.symm,comparison_regular_pair ((N.seed_probe c).change_atlas ha.symm).1]
  by_cases h : c = b <;> simpa only [h,ite_true,ite_false,mul_zero,mul_one] using! l

theorem seed_mixed (ha : M.atlas = N.atlas) (b c : Tip) :
    N.representsPair (M.seedField b) (N.seedField c) (if c = b then -1/2 else 0) := by
  have a := ((M.seed_probe b).change_atlas ha).seed_dual c
  rw [(M.exceptional_period b c false).2] at a
  unfold seedField
  rw [atFrame_change ha]
  by_cases h : c = b <;> simpa only [h,ite_true,ite_false,mul_zero,mul_one] using! a

end Ricci5.Kummer.Forms.IndependentMarking
