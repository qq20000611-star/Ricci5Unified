import Ricci5.KummerOrbitExceptionalConeSquare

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

def coneSeed (M : IndependentMarking) (b : Tip) (x : C2) :=
  M.boltFactor b • (bundled (signedCone (M.tip b) false) x -
    bundled (signedCone (M.tip b) true) x)

def seedSquare (M : IndependentMarking) (b : Tip) :=
  M.modePairing (M.seedField b) (M.seedField b)

theorem coneSeed_neg (M : IndependentMarking) (b : Tip) {x : C2} (hx : 0 < flatNorm x) :
    M.coneSeed b (-x) = M.coneSeed b x := by
  have hn : 0 < flatNorm (-x) := by simpa [flatNorm] using hx
  have e (s : Bool) : bundled (signedCone (M.tip b) s) (-x) =
      bundled (signedCone (M.tip b) s) x := by
    ext w
    rw [show w = ![w 0,w 1] by funext i;fin_cases i <;> rfl]
    let m := M.tip b
    have a := markedCone_sign m.scale (reorient m s).unit (reorient m s).band (component 0)
      x (w 0) (w 1)
    have t : bundled (signedCone m s) (-x) ![-w 0,-w 1] =
        bundled (signedCone m s) x ![w 0,w 1] := by
      rw [bundled_apply (signedCone_exact m s hn),bundled_apply (signedCone_exact m s hx)]
      exact a
    simpa only [←twoEvaluation_apply,map_neg,LinearMap.neg_apply,neg_neg] using t
  rw [coneSeed,coneSeed,e,e]

theorem seedSquare_frame (M : IndependentMarking) (b : Tip) {y : Resolved}
    (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S) :
    M.seedSquare b y = framePair F (M.exceptionalSeed b F.index F.parameter.val)
      (M.exceptionalSeed b F.index F.parameter.val) := by
  let G := M.atlas.frame y
  have hg := M.atlas.frame_active y
  let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
  have n := (M.exceptional_regular b).natural F G hf hg
  have e := cross_transform (T:=T) n n
  symm
  apply (div_eq_div_iff (area_nonzero F.index) (area_nonzero G.index)).mpr
  rw [e,area_jacobian F G]
  rw [show M.seedField b y = M.exceptionalSeed b G.index G.parameter.val from rfl]
  unfold T
  ring

theorem seedSquare_cap (M : IndependentMarking) (b : Tip) (i : Bool) (p : affineDomain)
    (hp : p.val.2 ≠ 0) :
    M.seedSquare b (chartParam b i p) = formPf (M.coneSeed b (capLift i p.val.2 p.val)) := by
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
  have e : formPf (M.exceptionalSeed b (.cap b i) p.val) =
      pf (fun v w => M.coneSeed b x ![v,w]) (D ∘ oriented) := by
    simp only [formPf,pf,h,Function.comp_apply]
  rw [pf_under_map,show D.toLinearMap.det = 1/4 from lift_det i hp] at e
  let F := (ChartIndex.cap b i).atParam p
  have hf : chartParam b i p ∈ F.index.active M.atlas.S := by
    exact trivial
  change M.seedSquare b ((ChartIndex.cap b i).param p) = _
  rw [M.seedSquare_frame b F hf,framePair,cross_diagonal]
  have d : Complex.normSq F.index.areaCoefficient = 1/4 := by
    change Complex.normSq (ChartIndex.cap b i).areaCoefficient = _
    cases i <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
  rw [d]
  change 2 * formPf (M.exceptionalSeed b (.cap b i) p.val) / _ = formPf (M.coneSeed b x)
  rw [e]
  unfold formPf
  ring

theorem seedSquare_encode (M : IndependentMarking) (b : Tip) (i : Bool)
    {x : C2} (hl : lead i x ≠ 0) (hx : flatNorm x < coreRadius^2) :
    M.seedSquare b (lift Hopf.north (quotientPoint (halfPeriod b + periods x))) =
      formPf (M.coneSeed b x) := by
  let p : affineDomain := ⟨encodeFlat i x,by
    change radiusSq (encodeFlat i x) < _
    rwa [(encode_pullbacks i hl).1]⟩
  have hp : p.val.2 ≠ 0 := pow_ne_zero 2 hl
  have hy := (regular_iff_normal_ne_zero b i p).mpr hp
  rw [←flatParam_encode b i x hl]
  change M.seedSquare b (lift Hopf.north (blowdown (chartParam b i p))) = _
  rw [lift_regular_inverse _ hy,M.seedSquare_cap b i p hp,capLift,localRoot_center hp]
  have e : flatPair i p.val.1 (lead i x) = x := by
    cases i <;> simp_all [p,encodeFlat,flatPair,lead,other]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show root p.val.2 ^ 2 = lead i x ^ 2 from root_sq _) with a|a
  · rw [a,e]
  · have n : flatPair i p.val.1 (-lead i x) = -x := by
      rw [←congrArg Neg.neg e]
      cases i <;> simp [flatPair]
    rw [a,n,M.coneSeed_neg b (flatNorm_positive (by
      intro h; subst x; cases i <;> exact hl rfl))]

theorem seedSquare_outside (M : IndependentMarking) (b : Tip) {y : Resolved}
    (hy : y ∉ closedCore (M.tip b).scale.S b) : M.seedSquare b y = 0 := by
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
  rw [M.seedSquare_frame b (M.atlas.frame y) (M.atlas.frame_active y),z,framePair,cross_zero_right,
    zero_div]

theorem coneSeed_outside (M : IndependentMarking) (b : Tip) {x : C2}
    (hx : 2*(M.tip b).scale.S < flatNorm x) : M.coneSeed b x = 0 := by
  have p : 0 < flatNorm x := lt_trans (mul_pos (by norm_num) (M.tip b).scale.hS) hx
  have e : bundled (signedCone (M.tip b) false) x = bundled (signedCone (M.tip b) true) x := by
    ext w
    rw [show w = ![w 0,w 1] by funext i;fin_cases i <;> rfl,
      bundled_apply (signedCone_exact _ false p),bundled_apply (signedCone_exact _ true p),
      signedCone_outer _ false hx,signedCone_outer _ true hx]
  rw [coneSeed,e,sub_self,smul_zero]

end Ricci5.Kummer.Forms.IndependentMarking
