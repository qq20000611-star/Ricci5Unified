import Ricci5.KummerOrbitExceptionalTranslate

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


theorem pair_add_exact {A B : PairField C2} {x : C2}
    (ha : LocallyExact A x) (hb : LocallyExact B x) : LocallyExact (A+B) x := by
  obtain ⟨a,sa⟩ := ha
  obtain ⟨b,sb⟩ := hb
  refine ⟨a+b,?_⟩
  filter_upwards [sa,sb] with y h k
  refine ⟨h.1.add k.1,?_⟩
  intro u v
  have p := h.1.differentiableAt (by simp)
  have q := k.1.differentiableAt (by simp)
  change A y u v + B y u v = _
  rw [h.2,k.2,dOne_apply p,dOne_apply q,dOne_apply (p.add q),fderiv_add p q]
  simp
  ring

def signedCone (m : Marking) (s : Bool) : PairField C2 :=
  markedCone m.scale (reorient m s).rotation (component 0)

def coneSum (m : Marking) := signedCone m false + signedCone m true

theorem signedCone_exact (m : Marking) (s : Bool) {x : C2} (h : 0 < flatNorm x) :
    LocallyExact (signedCone m s) x :=
  markedCone_local_primitive m.scale (reorient m s).unit (reorient m s).band _ h

theorem coneSum_inner (m : Marking) {x : C2} (hx : flatNorm x < m.scale.a^2) :
    coneSum m x = 0 := by
  funext v w
  change signedCone m false x v w + signedCone m true x v w = (0:ℝ)
  unfold signedCone
  rw [markedCone_inner _ _ _ hx,markedCone_inner _ _ _ hx]
  norm_num [reorient,component,imaginary,cone]

theorem coneSum_exact (m : Marking) (x : C2) : LocallyExact (coneSum m) x := by
  by_cases h : 0 < flatNorm x
  · exact pair_add_exact (signedCone_exact m false h) (signedCone_exact m true h)
  · have a := m.scale.ha
    have hx : flatNorm x < m.scale.a^2 := by nlinarith
    apply (locallyExact_dOne (constantPrimitive 0).contDiff x).congr
    filter_upwards [Concentration.flatNorm_continuous.continuousAt.eventually
      (gt_mem_nhds hx)] with y hy
    rw [coneSum_inner m hy]
    funext u v
    rw [constantPrimitive_d]
    rfl

theorem signedCone_outer (m : Marking) (s : Bool) {x : C2} (h : 2*m.scale.S < flatNorm x)
    (u v : C2) : signedCone m s x u v = euclidean (component 0) u v :=
  markedCone_outer m.scale m.fits (reorient m s).unit (reorient m s).band rfl h u v

theorem cone_outside (m : Marking) {x : C2}
    (hx : x ∉ closedBall (0:C2) (2*m.scale.S+1)) : 2*m.scale.S < flatNorm x := by
  by_contra! h
  have H : ‖x.1‖^2+‖x.2‖^2 ≤ 2*m.scale.S := by
    simpa [flatNorm,Complex.normSq_eq_norm_sq] using h
  exact hx (mem_closedBall_zero_iff.mpr (max_le (by nlinarith [sq_nonneg ‖x.2‖])
    (by nlinarith [sq_nonneg ‖x.1‖])))

theorem coneSum_integral (m : Marking) :
    ∃ Y : Two, (∀ u v, Y ![u,v] = euclidean (component 0) u v + euclidean (component 0) u v) ∧
      Integrable (fun x => formPf (bundled (coneSum m) x) - formPf Y) windowHaar ∧
      (∫ x, formPf (bundled (coneSum m) x) - formPf Y ∂windowHaar) = 0 := by
  have c := isCompact_closedBall (0:C2) (2*m.scale.S+1)
  obtain ⟨z,hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp c.ne_univ
  let Y := bundled (coneSum m) z
  have out (x : C2) (hx : x ∉ closedBall (0:C2) (2*m.scale.S+1)) (u v : C2) :
      bundled (coneSum m) x ![u,v] = euclidean (component 0) u v + euclidean (component 0) u v := by
    rw [bundled_apply (coneSum_exact m x)]
    exact congrArg₂ (· + ·) (signedCone_outer m false (cone_outside m hx) u v)
      (signedCone_outer m true (cone_outside m hx) u v)
  let U : PairField C2 := coneSum m + (fun y u v => dOne (constantPrimitive (-Y)) y ![u,v])
  have h (x) : LocallyExact U x := pair_add_exact (coneSum_exact m x)
    (locallyExact_dOne (constantPrimitive (-Y)).contDiff x)
  have e (x) : bundled U x = bundled (coneSum m) x + -Y := by
    ext w
    rw [show w = ![w 0,w 1] by funext i;fin_cases i <;> rfl,bundled_apply (h x),
      ContinuousAlternatingMap.add_apply,bundled_apply (coneSum_exact m x)]
    simp only [U,Pi.add_apply,constantPrimitive_d]
  have cp : HasCompactSupport (bundled U) := by
    apply HasCompactSupport.intro c
    intro x hx
    have a : bundled (coneSum m) x = Y := by
      ext w
      rw [show w = ![w 0,w 1] by funext i;fin_cases i <;> rfl,out x hx,out z hz]
    rw [e,a,add_neg_cancel]
  refine ⟨Y,out z hz,?_⟩
  have eq (x) : Y + bundled U x = bundled (coneSum m) x := by rw [e]; abel
  simpa only [eq] using compact_pf_shift h cp Y

theorem coneSum_defect (m : Marking) :
    Integrable (fun x => formPf (bundled (coneSum m) x) - 4) windowHaar ∧
    (∫ x, formPf (bundled (coneSum m) x) - 4 ∂windowHaar) = 0 := by
  obtain ⟨Y,e,h⟩ := coneSum_integral m
  have a : formPf Y = 4 := by
    norm_num [formPf,pf,e,oriented,euclidean,component,imaginary,euclideanFrame,
      HermitianCoframe.pair,Complex.mul_im,Complex.mul_re]
  rwa [a] at h

theorem pf_difference (A B : Two) :
    formPf (A-B) = 2*((formPf A - 1) + (formPf B - 1)) - (formPf (A+B) - 4) := by
  simp only [formPf,pf,ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.add_apply]
  ring

theorem signedCone_difference (m : Marking) {x : C2} (hx : 0 < flatNorm x) :
    formPf (bundled (signedCone m false) x - bundled (signedCone m true) x) =
      2*((formPf (bundled (signedCone m false) x) - 1) +
        (formPf (bundled (signedCone m true) x) - 1)) - (formPf (bundled (coneSum m) x) - 4) := by
  have e : bundled (coneSum m) x =
      bundled (signedCone m false) x + bundled (signedCone m true) x := by
    ext w
    rw [show w = ![w 0,w 1] by funext i;fin_cases i <;> rfl,
      bundled_apply (coneSum_exact m x),ContinuousAlternatingMap.add_apply,
      bundled_apply (signedCone_exact m false hx),bundled_apply (signedCone_exact m true hx)]
    rfl
  rw [e,pf_difference]

end Ricci5.Kummer.Forms.IndependentMarking
