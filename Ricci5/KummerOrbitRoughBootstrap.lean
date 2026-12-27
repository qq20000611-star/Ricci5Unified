import Ricci5.KummerOrbitRoughEmbedding
import Ricci5.KummerOrbitRoughAffine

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


set_option synthInstance.maxHeartbeats 160000
local instance instRoughBootstrapTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

structure SpatialEquation (W X : Labels × C2 → ChartTriple) (u : Labels) : Prop where
  sw : ∀ x : C2, ContDiffAt ℝ ∞ W (u,x)
  sm : ∀ x ∈ modeBall, ContDiffAt ℝ 3 (fun y => X (u,y)) x
  df : ∀ x ∈ modeBall, DifferentiableAt ℝ X (u,x)
  cl : ∀ x ∈ modeBall, ∀ j, extDeriv (fun y => X (u,y) j) x = 0
  neg : ∀ x ∈ modeBall, coupledNegative (coupledSymbol (W (u,x)) (X (u,x)))
  eq : ∀ x ∈ modeBall, ∀ v : Labels × C2, ∀ j,
    balanceVariation j (W (u,x)) (X (u,x)) (fderiv ℝ W (u,x) v) (fderiv ℝ X (u,x) v) = 0

variable {W X : Labels × C2 → ChartTriple} {u : Labels} {o : C2} {ρ : ℝ}

theorem SpatialEquation.gain (a : SpatialEquation W X u) (sub : closedBall o ρ ⊆ modeBall)
    {n : ℕ} (h : TripleOrder (n+1) o ρ (fun y => X (u,y))) (v : Labels × C2)
    (weak : ∀ S : Set C2, IsCompact S → S ⊆ modeBall →
      ∀ j, WeakPatch S (fun y => fderiv ℝ X (u,y) v j)) :
    TripleOrder (n+1) o ρ (fun y => fderiv ℝ X (u,y) v) := by
  intro r hr L
  obtain ⟨s,rs,sρ⟩ := exists_between hr.2
  have inc := (closedBall_subset_closedBall (x:=o) sρ.le).trans sub
  have incl : ContDiff ℝ ∞ (fun y : C2 => (u,y)) := contDiff_const.prodMk contDiff_id
  have w : ContDiff ℝ ∞ (fun y => W (u,y)) :=
    contDiff_iff_contDiffAt.mpr fun x => (a.sw x).comp x incl.contDiffAt
  have dw : ContDiff ℝ ∞ (fun y => fderiv ℝ W (u,y) v) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (((a.sw x).fderiv_right (m:=∞) (by simp)).comp x incl.contDiffAt).clm_apply contDiffAt_const
  have reg (x) (hx : x ∈ closedBall o s) : ContDiffAt ℝ 3
      (fun y => coupledSymbol (W (u,y)) (X (u,y))) x := by
    have c := (w.of_le (m:=3) (by simp)).contDiffAt (x:=x)
    have t := ((coupledSymbol_smooth.of_le (m:=3) (by simp)).contDiffAt
        (x:=(W (u,x),X (u,x)))).comp x (c.prodMk (a.sm x (inc hx)))
    exact t
  have hs : s ∈ Ioo (0:ℝ) ρ := ⟨hr.1.trans rs,sρ⟩
  have src := h.source (Y:=fun y => fderiv ℝ X (u,y) v) hs w dw
    (fun x hx => a.eq x (sub hx) v)
  exact rough_order n (weak _ (isCompact_closedBall _ _) inc) reg (fun x hx => a.neg x (inc hx))
    (h.symbol hs w) src r ⟨hr.1,rs⟩ L

theorem SpatialEquation.all_orders (a : SpatialEquation W X u) (sub : closedBall o ρ ⊆ modeBall)
    (n : ℕ) : TripleOrder n o ρ (fun y => X (u,y)) := by
  induction n with
  | zero =>
    exact tripleOrder_regular fun x hx => (a.sm x (sub hx)).of_le (by norm_num)
  | succ n ih =>
    cases n with
    | zero => exact tripleOrder_regular fun x hx => (a.sm x (sub hx)).of_le (by norm_num)
    | succ n =>
      apply TripleOrder.advance (fun x hx => a.sm x (sub hx)) ih
      intro v r hr L
      have est := a.gain sub ih (0,v) (fun _ hk hs => spatial_weak_patch a.sm a.df a.cl hk hs v)
      obtain ⟨f,hf,cf,ef⟩ := est r hr L
      refine ⟨f,hf,cf,?_⟩
      intro x hx
      have g : HasFDerivAt (fun y => (u,y)) (ContinuousLinearMap.inr ℝ Labels C2) x :=
        (hasFDerivAt_const u x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
      have d := (a.df x (sub (closedBall_subset_closedBall hr.2.le hx))).hasFDerivAt.comp x g
      exact (ef hx).trans (congrArg L (DFunLike.congr_fun d.fderiv v).symm)

theorem SpatialEquation.smooth (a : SpatialEquation W X u) :
    ContDiffOn ℝ ∞ (fun y => X (u,y)) modeBall :=
  smooth_of_all_orders (fun x hx => (a.sm x hx).continuousAt.continuousWithinAt)
    (fun _ _ sub => a.all_orders sub)

end Ricci5.Kummer.Forms.IndependentMarking
