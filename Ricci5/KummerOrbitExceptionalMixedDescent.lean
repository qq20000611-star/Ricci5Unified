import Ricci5.KummerOrbitExceptionalMixedCone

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


open Hopf
open private wrapped_small from Ricci5.KummerBackgroundCover

theorem markedLift_neg (m : Marking) (e : ℍ) {x : C2} (hx : 0 < flatNorm x) :
    bundled (markedLift m e) (-x) = bundled (markedLift m e) x := by
  have hn : 0 < flatNorm (-x) := by simpa [flatNorm] using hx
  ext w
  rw [show w = ![w 0,w 1] by funext i;fin_cases i <;> rfl]
  have t : bundled (markedLift m e) (-x) ![-w 0,-w 1] =
      bundled (markedLift m e) x ![w 0,w 1] := by
    rw [bundled_apply (markedLift_exact m e hn),bundled_apply (markedLift_exact m e hx)]
    exact markedCone_sign m.scale m.unit m.band e x _ _
  simpa only [←twoEvaluation_apply,map_neg,LinearMap.neg_apply,neg_neg] using t

def liftedPair (M : IndependentMarking) (b : Tip) (r : ℍ) (x : C2) :=
  formPfCross (M.coneSeed b x) (bundled (markedLift (M.tip b) r) x) / 2

theorem liftedPair_eq (M : IndependentMarking) (b : Tip) (r : ℍ) (x : C2) :
    M.liftedPair b r x = (M.boltFactor b / 2) * coneMixed (M.tip b) r x := by
  rw [liftedPair,coneSeed,←crossFunctional_apply,map_smul,smul_eq_mul,crossFunctional_apply,coneMixed]
  ring

theorem liftedPair_neg (M : IndependentMarking) (b : Tip) (r : ℍ) {x : C2} (hx : 0 < flatNorm x) :
    M.liftedPair b r (-x) = M.liftedPair b r x := by
  rw [liftedPair,liftedPair,M.coneSeed_neg b hx,markedLift_neg _ _ hx]

theorem markedSeedPair_frame (M : IndependentMarking) (b : Tip) {r : ℍ} (hr : r.re = 0) {y : Resolved}
    (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S) :
    M.markedSeedPair b r y = framePair F (M.exceptionalSeed b F.index F.parameter.val)
      (M.markedTest r F.index F.parameter.val) := by
  let G := M.atlas.frame y
  have hg := M.atlas.frame_active y
  let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
  have n := (M.exceptional_regular b).natural F G hf hg
  have e := cross_transform (T:=T) n ((M.marked_regular hr).natural F G hf hg)
  symm
  apply (div_eq_div_iff (area_nonzero F.index) (area_nonzero G.index)).mpr
  rw [e,area_jacobian F G]
  rw [show M.seedField b y = M.exceptionalSeed b G.index G.parameter.val from rfl,
    show M.atFrame (M.markedTest r) y = M.markedTest r G.index G.parameter.val from rfl]
  unfold T
  ring

theorem markedSeedPair_cap (M : IndependentMarking) (b : Tip) {r : ℍ} (hr : r.re = 0) (i : Bool) (p : affineDomain)
    (hp : p.val.2 ≠ 0) :
    M.markedSeedPair b r (chartParam b i p) = M.liftedPair b r (capLift i p.val.2 p.val) := by
  let m := M.tip b
  let x := capLift i p.val.2 p.val
  let D := fderiv ℝ (capLift i p.val.2) p.val
  have hx : 0 < flatNorm x := by
    rw [lift_norm i hp hp]
    exact radiusSq_pos hp
  have a (s : Bool) (v w : C2) :
      (M.changeTip b s).markedTest (component 0) (.cap b i) p.val ![v,w] =
        bundled (signedCone m s) x ![D v,D w] := by
    rw [markedTest,field,bundled_apply (((M.changeTip b s).tip (index (.cap b i))).field_exact _ _ _),
      bundled_apply (signedCone_exact m s hx)]
    simp only [index,changeTip,↓reduceIte,Marking.field,capField,hp,↓reduceIte]
    rfl
  have h (v w : C2) : M.exceptionalSeed b (.cap b i) p.val ![v,w] =
      M.coneSeed b x ![D v,D w] := by
    simp only [exceptionalSeed,Pi.smul_apply,Pi.sub_apply,ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sub_apply,a,coneSeed,m]
  have k (v w : C2) : M.markedTest r (.cap b i) p.val ![v,w] =
      bundled (markedLift m r) x ![D v,D w] := by
    rw [markedTest,field,bundled_apply ((M.tip (index (.cap b i))).field_exact _ _ _),
      bundled_apply (markedLift_exact m r hx)]
    simp only [index,Marking.field,capField,hp,↓reduceIte]
    rfl
  have tr := cross_transform (T:=D) h k
  rw [show D.toLinearMap.det = 1/4 from lift_det i hp] at tr
  let F := (ChartIndex.cap b i).atParam p
  have hf : chartParam b i p ∈ F.index.active M.atlas.S := by
    exact trivial
  change M.markedSeedPair b r ((ChartIndex.cap b i).param p) = _
  rw [M.markedSeedPair_frame b hr F hf,framePair]
  have d : Complex.normSq F.index.areaCoefficient = 1/4 := by
    change Complex.normSq (ChartIndex.cap b i).areaCoefficient = _
    cases i <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
  rw [d]
  change formPfCross (M.exceptionalSeed b (.cap b i) p.val) (M.markedTest r (.cap b i) p.val) / _ =
    formPfCross (M.coneSeed b x) (bundled (markedLift m r) x) / 2
  rw [tr]
  ring

theorem markedSeedPair_encode (M : IndependentMarking) (b : Tip) {r : ℍ} (hr : r.re = 0) (i : Bool)
    {x : C2} (hl : lead i x ≠ 0) (hx : flatNorm x < coreRadius^2) :
    M.markedSeedPair b r (lift Hopf.north (quotientPoint (halfPeriod b + periods x))) =
      M.liftedPair b r x := by
  let p : affineDomain := ⟨encodeFlat i x,by
    change radiusSq (encodeFlat i x) < _
    rwa [(encode_pullbacks i hl).1]⟩
  have hp : p.val.2 ≠ 0 := pow_ne_zero 2 hl
  have hy := (regular_iff_normal_ne_zero b i p).mpr hp
  rw [←flatParam_encode b i x hl]
  change M.markedSeedPair b r (lift Hopf.north (blowdown (chartParam b i p))) = _
  rw [lift_regular_inverse _ hy,M.markedSeedPair_cap b hr i p hp,capLift,localRoot_center hp]
  have e : flatPair i p.val.1 (lead i x) = x := by
    cases i <;> simp_all [p,encodeFlat,flatPair,lead,other]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show root p.val.2 ^ 2 = lead i x ^ 2 from root_sq _) with a|a
  · rw [a,e]
  · have n : flatPair i p.val.1 (-lead i x) = -x := by
      rw [←congrArg Neg.neg e]
      cases i <;> simp [flatPair]
    rw [a,n,M.liftedPair_neg b r (flatNorm_positive (by
      intro h; subst x; cases i <;> exact hl rfl))]

theorem markedSeedPair_outside (M : IndependentMarking) (b : Tip) (r : ℍ) {y : Resolved}
    (hy : y ∉ closedCore (M.tip b).scale.S b) : M.markedSeedPair b r y = 0 := by
  have z (F : SurfaceFrame y) : M.exceptionalSeed b F.index F.parameter.val = 0 := by
    obtain ⟨i,p,rfl⟩ := F
    cases i with
    | window w => exact M.exceptional_window b w _
    | cap c s =>
      by_cases a : c = b
      · subst c
        apply M.exceptional_exterior
        by_contra! h
        apply hy
        obtain ⟨hr,hd⟩ := cap_radius_data b s p
        change radius b (blowdown (chartParam b s p)) ≤ _ ∧ denominator b (blowdown (chartParam b s p)) ≤ _
        rw [hr,hd]
        refine ⟨(wrapped_small ?_).le,h⟩
        exact (line_mass s p.val).trans_lt (h.trans_lt (M.tip b).scale.fit)
      · exact M.exceptional_other a s _
  unfold markedSeedPair modePairing seedField atFrame
  rw [z,framePair,cross_commute,cross_zero_right,zero_div]

end Ricci5.Kummer.Forms.IndependentMarking
