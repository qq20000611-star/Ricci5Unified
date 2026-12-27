import Ricci5.KummerOrbitFrameChange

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
open CapScale


def boltUpdate (side : Bool) : ChangeData × (ℝ × BoltData) → BoltData
  | ((_,(i,j,k),l,h,_),(a,t,_,_,_,v,w)) =>
    let e : ℝ := if side then 1/2 else -(1/2)
    (t*h,(a*l)^2 * i,e*j,e*k,v,w)

theorem boltUpdate_smooth (side : Bool) : ContDiff ℝ ∞ (boltUpdate side) := by
  unfold boltUpdate
  fun_prop

theorem boltUpdate_eq {R r : ℝ} (rp : 0 < R) (hr : 0 < r)
    {p u w : Labels} {s : Tip → Bool} {M N : IndependentMarking}
    (a : M.Realizes (relativePeriod (R^8) p u) s)
    (d : N.Realizes (relativePeriod (R^8) p w) s) (b : Tip) (j : Fin 3) (side : Bool) (v t : C2) :
    boltUpdate side (frameChange s b j (p+w) (p+u),(M.tip b).scale.a/r,
      boltData (M.tip b) side r j v t) = boltData (N.tip b) side r j v t := by
  have ap := (M.tip b).scale.ha
  have np := (N.tip b).scale.ha
  rw [frameChange_eq rp a d]
  simp only [boltUpdate,boltData,linkCoeff,
    show r / (M.tip b).scale.a * ((M.tip b).scale.a / (N.tip b).scale.a) = r/(N.tip b).scale.a by field_simp,
    show (M.tip b).scale.a/r * ((N.tip b).scale.a / (M.tip b).scale.a) = (N.tip b).scale.a/r by field_simp]

def capReading (M : Labels → IndependentMarking) (b : Tip) (side : Bool) (r : ℝ)
    (o : C2) (θ : ℝ) (j : Fin 3) (v t : C2) (q : Labels) (x : C2) :=
  (M q).unitFrame (.cap b side) r (zoom o θ θ x) j ![v,t]

theorem bolt_param_rate {d : ℝ} (hd : 0 < d) (C D : ℝ) (n : ℕ) (side : Bool) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {R : ℝ}, 0 < R → ∀ (M : Labels → IndependentMarking)
      (s : Tip → Bool) (p u v : Labels), p+u ∈ frameInterior C d s → ‖v‖ ≤ 1 →
      (∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s) →
      ∀ (b : Tip) (o : C2) {r θ : ℝ}, 0 < r → θ ∈ Ioc (0:ℝ) (1/64) →
      r/((M u).tip b).scale.a ≤ D → ((M u).tip b).scale.a/r ≤ D →
      ∀ x, ‖zoom o θ θ x‖ ≤ 2 → radiusSq (dilate r (zoom o θ θ x)) < ((M u).tip b).scale.a^2 →
      ∀ (j : Fin 3) (a t : C2), ‖a‖ ≤ 1 → ‖t‖ ≤ 1 → ∀ l, Short l → l.length ≤ n →
      ‖jetList l (paramRate (capReading M b side r o θ j a t) u v) x‖ ≤ G := by
  let K := closedBall (0:BoltData) (max D (max (D^2) 1)) ×ˢ closedBall (0:C2) 2
  have cp : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let K' := closedBall (0:ℝ × BoltData) (max D (max (D^2) 1)) ×ˢ closedBall (0:C2) 2
  have cp' : IsCompact K' := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨G,gp,bd⟩ := frame_model_rate hd C cp' (boltUpdate side) (boltUpdate_smooth side)
    cp boltValue (fun _ _ => boltValue_smooth.contDiffAt) n
  refine ⟨G,gp,?_⟩
  intro R rp M s p u v mem hv real b o r θ hr ht lo hi x hx inner j a t ha ht'
  let N := (M u).tip b
  let e := (N.scale.a/r,boltData N side r j a t)
  have en := boltData_bound N side hr lo hi j ha ht'
  have h0 := real.self_of_nhds
  refine bd s b j p u v mem hv e o ht x ?_ ?_ _ ?_
  · refine ⟨mem_closedBall_zero_iff.mpr ?_,mem_closedBall_zero_iff.mpr hx⟩
    rw [Prod.norm_def,max_le_iff]
    exact ⟨by rw [Real.norm_of_nonneg (div_pos N.scale.ha hr).le]; exact hi.trans (le_max_left _ _),en⟩
  · dsimp only [e,N]
    rw [boltUpdate_eq rp hr h0 h0]
    exact ⟨mem_closedBall_zero_iff.mpr en,mem_closedBall_zero_iff.mpr hx⟩
  · have co : Continuous (fun y => radiusSq (dilate r (zoom o θ θ y))) :=
      radiusSq_continuous.comp ((dilate_continuous r).comp (zoom_smooth _ _ _).continuous)
    filter_upwards [co.continuousAt.eventually (gt_mem_nhds inner)] with y hy
    have ct := (frame_param_cont rp real b).1.pow 2
    filter_upwards [real,ct.eventually (lt_mem_nhds hy)] with w hw hw'
    dsimp only [e,N,capReading]
    rw [boltUpdate_eq rp hr h0 hw]
    exact bolt_value (M w) b side hr hw' j a t

end Ricci5.Kummer.Forms.IndependentMarking
