import Ricci5.KummerOrbitExceptionalMarkedMoment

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


def coneAxis (m : Marking) (e : ℍ) := (star m.rotation * e * m.rotation).imI

def markedLift (m : Marking) (e : ℍ) := markedCone m.scale m.rotation e

def cancelWeight (m : Marking) (e : ℍ) (s : Bool) :=
  if s then coneAxis m e else -coneAxis m e

def cancelled (m : Marking) (e : ℍ) (s : Bool) : PairField C2 :=
  markedLift m e + cancelWeight m e s • signedCone m s

theorem pair_smul_exact {A : PairField C2} {x : C2} (ha : LocallyExact A x) (r : ℝ) :
    LocallyExact (r • A) x := by
  obtain ⟨a,sa⟩ := ha
  refine ⟨r • a,?_⟩
  filter_upwards [sa] with y h
  refine ⟨h.1.const_smul r,?_⟩
  intro u v
  have p := h.1.differentiableAt (by simp)
  change r * A y u v = _
  rw [h.2,dOne_apply p,dOne_apply (p.const_smul r),fderiv_const_smul_field]
  simp [mul_sub]

theorem markedLift_exact (m : Marking) (e : ℍ) {x : C2} (hx : 0 < flatNorm x) :
    LocallyExact (markedLift m e) x := markedCone_local_primitive _ m.unit m.band e hx

theorem cancelled_punctured (m : Marking) (e : ℍ) (s : Bool) {x : C2} (hx : 0 < flatNorm x) :
    LocallyExact (cancelled m e s) x := pair_add_exact (markedLift_exact m e hx)
      (pair_smul_exact (signedCone_exact m s hx) _)

theorem cancelled_inner (m : Marking) (e : ℍ) (s : Bool) {x : C2}
    (hx : flatNorm x < m.scale.a^2) (v w : C2) :
    cancelled m e s x v w = (star m.rotation*e*m.rotation).imJ * (area v w).re +
      (star m.rotation*e*m.rotation).imK * (area v w).im := by
  change markedCone _ _ _ x v w + cancelWeight m e s * markedCone _ _ _ x v w = _
  rw [markedCone_inner _ _ _ hx,markedCone_inner _ _ _ hx]
  cases s <;> norm_num [cone,cancelWeight,coneAxis,reorient,component,imaginary] <;> ring

theorem cancelled_exact (m : Marking) (e : ℍ) (s : Bool) (x : C2) :
    LocallyExact (cancelled m e s) x := by
  by_cases h : 0 < flatNorm x
  · exact cancelled_punctured m e s h
  have p := m.scale.ha
  have hx : flatNorm x < m.scale.a^2 := by nlinarith
  let z : C2 := (⟨m.scale.a/2,0⟩,0)
  have nz : flatNorm z = (m.scale.a/2)^2 := by simp [z,flatNorm,Complex.normSq_apply,pow_two]
  have hz : 0 < flatNorm z := by rw [nz]; positivity
  have lz : flatNorm z < m.scale.a^2 := by rw [nz]; nlinarith
  let Y := bundled (cancelled m e s) z
  apply (locallyExact_dOne (constantPrimitive Y).contDiff x).congr
  filter_upwards [Concentration.flatNorm_continuous.continuousAt.eventually
    (gt_mem_nhds hx)] with y hy
  funext v w
  rw [constantPrimitive_d,bundled_apply (cancelled_punctured m e s hz),
    cancelled_inner m e s lz,cancelled_inner m e s hy]

theorem cancelled_eval (m : Marking) (e : ℍ) (s : Bool) {x : C2} (hx : 0 < flatNorm x) :
    bundled (cancelled m e s) x = bundled (markedLift m e) x +
      cancelWeight m e s • bundled (signedCone m s) x := by
  ext w
  rw [show w = ![w 0,w 1] by funext i;fin_cases i <;> rfl,bundled_apply (cancelled_exact m e s x),
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    bundled_apply (markedLift_exact m e hx),bundled_apply (signedCone_exact m s hx)]
  rfl

theorem markedLift_square (m : Marking) {e : ℍ} (he : e.re = 0) {x : C2} (hx : 0 < flatNorm x) :
    formPf (bundled (markedLift m e) x) = Quaternion.normSq e + coneDefect m x * coneAxis m e ^ 2 := by
  let q := m.rotation
  let P := m.scale
  let f := twist P.a (star q)
  have u : Quaternion.normSq q = 1 := m.unit
  have hu := (Quaternion.normSq_star q).trans u
  have hr : -(1/2:ℝ) ≤ (star q).re := by simpa using m.band
  have norm : flatNorm (f x) = flatNorm x := twist_norm P.a hu hr x
  obtain ⟨i,hi⟩ : ∃ i, lead i (f x) ≠ 0 := by
    by_contra! h
    have a : (f x).1 = 0 := h false
    have b : (f x).2 = 0 := h true
    rw [←norm] at hx
    simp [flatNorm,a,b] at hx
  let B := dOne (referenceOne P (.cap 0 i) (star q*e*q)) (encodeFlat i (f x))
  let D := fderiv ℝ (encodeFlat i) (f x)
  let T := fderiv ℝ f x
  have a (v w : C2) : bundled (markedLift m e) x ![v,w] = B ![D (T v),D (T w)] := by
    rw [bundled_apply (markedLift_exact m e hx)]
    exact (encode_form P _ 0 i hi (T v) (T w)).symm
  have b : formPf (bundled (markedLift m e) x) =
      pf (fun v w => B ![v,w]) (D ∘ (T ∘ oriented)) := by
    simp only [formPf,pf,a,Function.comp_apply]
  rw [b,pf_under_map,pf_under_map,show D.toLinearMap.det = 4 from encode_det i hi,
    show T.toLinearMap.det = 1 from twist_det P.ha hu hr x,one_mul]
  unfold B
  rw [rotated_pf P 0 i u he,capD,(encode_pullbacks i hi).1,norm]
  rfl

theorem cancelled_outer (m : Marking) {e : ℍ} (he : e.re = 0) (s : Bool) {x z : C2}
    (hx : 2*m.scale.S < flatNorm x) (hz : 2*m.scale.S < flatNorm z) :
    bundled (cancelled m e s) x = bundled (cancelled m e s) z := by
  have a (y : C2) (h : 2*m.scale.S < flatNorm y) (v w : C2) :
      bundled (cancelled m e s) y ![v,w] = euclidean e v w +
        cancelWeight m e s * euclidean (component 0) v w := by
    rw [bundled_apply (cancelled_exact m e s y)]
    change markedCone _ _ _ y v w + cancelWeight m e s * signedCone m s y v w = _
    rw [markedCone_outer _ m.fits m.unit m.band he h,signedCone_outer m s h]
  ext w
  rw [show w = ![w 0,w 1] by funext i;fin_cases i <;> rfl,a x hx,a z hz]

theorem cancelled_integral (m : Marking) {e : ℍ} (he : e.re = 0) (s : Bool) {z : C2}
    (hz : 2*m.scale.S < flatNorm z) :
    Integrable (fun x => formPf (bundled (cancelled m e s) x) -
      formPf (bundled (cancelled m e s) z)) windowHaar ∧
    (∫ x, formPf (bundled (cancelled m e s) x) -
      formPf (bundled (cancelled m e s) z) ∂windowHaar) = 0 := by
  have c := isCompact_closedBall (0:C2) (2*m.scale.S+1)
  let Y := bundled (cancelled m e s) z
  let U : PairField C2 := cancelled m e s + (fun y u v => dOne (constantPrimitive (-Y)) y ![u,v])
  have h (x) : LocallyExact U x := pair_add_exact (cancelled_exact m e s x)
    (locallyExact_dOne (constantPrimitive (-Y)).contDiff x)
  have expU (x) : bundled U x = bundled (cancelled m e s) x + -Y := by
    ext w
    rw [show w = ![w 0,w 1] by funext i;fin_cases i <;> rfl,bundled_apply (h x),
      ContinuousAlternatingMap.add_apply,bundled_apply (cancelled_exact m e s x)]
    simp only [U,Pi.add_apply,constantPrimitive_d]
  have cp : HasCompactSupport (bundled U) := by
    apply HasCompactSupport.intro c
    intro x hx
    have a : bundled (cancelled m e s) x = Y := cancelled_outer m he s (cone_outside m hx) hz
    rw [expU,a,add_neg_cancel]
  have eq (x) : Y + bundled U x = bundled (cancelled m e s) x := by rw [expU]; abel
  simpa only [eq] using compact_pf_shift h cp Y
end Ricci5.Kummer.Forms.IndependentMarking
