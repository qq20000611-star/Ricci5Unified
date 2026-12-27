import Ricci5.KummerOrbitDiskExact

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
local instance instDiskStepTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {S : Set Labels} {r R : ℝ} {P : Labels → C2 → WedgeRows}
    {B : Labels → C2 → Two} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def DiskJoint (S : Set Labels) (R : ℝ) (f : Labels → C2 → E) : Prop :=
  ∀ u ∈ S, ∀ x ∈ closedBall (0:C2) R, ContDiffAt ℝ ∞
    (fun z : Labels × C2 => f z.1 z.2) (u,x)

theorem DiskJoint.spatial {f : Labels → C2 → E} (d : DiskJoint S R f)
    (u) (hu : u ∈ S) (x) (hx : x ∈ closedBall (0:C2) R) : ContDiffAt ℝ ∞ (f u) x :=
  (d u hu x hx).comp (f:=fun y : C2 => (u,y)) x (contDiffAt_const.prodMk contDiffAt_id)

theorem DiskJoint.along {f : Labels → C2 → E} (d : DiskJoint S R f) (v : C2) :
    DiskJoint S R (fun u => along v (f u)) := by
  let F := fun z : Labels × C2 => f z.1 z.2
  intro u hu x hx
  have g : ContDiffAt ℝ ∞ (fun z : Labels × C2 => fderiv ℝ F z (0,v)) (u,x) :=
    ((d u hu x hx).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  apply g.congr_of_eventuallyEq
  filter_upwards [((d u hu x hx).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with z h
  have i : HasFDerivAt (fun y => (z.1,y)) (ContinuousLinearMap.inr ℝ Labels C2) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id (𝕜:=ℝ) z.2)
  exact DFunLike.congr_fun (((h.differentiableAt one_ne_zero).hasFDerivAt.comp z.2 i).fderiv) v

theorem DiskSmooth.cut {f : Labels → C2 → E} (h : DiskSmooth S R f) (op : IsOpen S)
    {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ) :
    DiskSmooth S R (fun u x => χ x • f u x) := by
  let A := fun (_ : Labels) (x : C2) => χ x • ContinuousLinearMap.id ℝ E
  have reg : DiskJoint S R A := fun _ _ _ _ =>
    (hc.contDiffAt.comp _ contDiffAt_snd).smul contDiffAt_const
  exact h.apply (A:=A) op reg

theorem DiskSymbol.step (h : DiskSymbol S R P) (rp : 0 < r) (lt : r < R)
    (flat : ∀ u ∈ S, FlatSystem 0 (closedBall (0:C2) R) (B u))
    (base : DiskSmooth S R B) (v : C2)
    (src : DiskSmooth S R (fun u => along v (applyRows (P u) (B u)))) :
    DiskSmooth S r (fun u => along v (B u)) := by
  let χ : ContDiffBump (0:C2) := ⟨(r+R)/2,R,by linarith,by linarith⟩
  have hc : ContDiff ℝ ∞ (χ : C2 → ℝ) := χ.contDiff
  have sup : tsupport (χ : C2 → ℝ) ⊆ closedBall (0:C2) R := χ.tsupport_eq.subset
  let a := fun u => cartanCut χ v (B u)
  have sm (u) (hu : u ∈ S) := cut_smooth hc sup (B:=B u) (fun x hx => (flat u hu x hx).1) v
  have reg : DiskJoint S R P := h.reg
  let A := fun u => cartanError (P u) χ v
  have ca : DiskJoint S R A := by
    intro u hu x hx
    have cv : ContDiffAt ℝ ∞ (fun z : Labels × C2 => fderiv ℝ (χ : C2 → ℝ) z.2) (u,x) :=
      (hc.fderiv_right (m:=∞) (by simp)).contDiffAt.comp _ contDiffAt_snd
    have cw := (wedgeBy.contDiff.contDiffAt.comp (u,x) cv).clm_comp
      (contDiffAt_const (c:=insertDir v))
    exact ((h.reg u hu x hx).clm_comp cw).sub
      ((hc.contDiffAt.comp (u,x) contDiffAt_snd).smul (reg.along v u hu x hx))
  have F : DiskSmooth S R (fun u x => P u x (dOne (a u) x)) := by
    apply ((src.cut h.op hc).add (base.apply (A:=A) h.op ca)).congr
    intro u hu x hx
    exact (sub_eq_iff_eq_add.mp (cartanRows
      ((reg.spatial u hu x hx).differentiableAt (by simp)) (hc.differentiable (by simp) x)
      ((flat u hu x hx).1.differentiableAt (by simp)) (flat u hu x hx).2.1 v)).symm
  apply ((h.exact_smooth (fun u hu => (sm u hu).1) (fun u hu => (sm u hu).2) F).restrict lt.le).congr
  intro u hu x hx
  have one : (χ : C2 → ℝ) =ᶠ[𝓝 x] 1 :=
    χ.eventuallyEq_one_of_mem_ball (closedBall_subset_ball (by change r < (r+R)/2;linarith) hx)
  have e : fderiv ℝ (χ : C2 → ℝ) x = 0 := by
    rw [one.fderiv_eq]
    exact fderiv_const_apply (𝕜:=ℝ) (1:ℝ)
  have m := flat u hu x (closedBall_subset_closedBall lt.le hx)
  unfold along
  rw [cartanCut_deriv (hc.differentiable (by simp) x) (m.1.differentiableAt (by simp)) m.2.1,
    e,one.self_of_nhds]
  simp

end Ricci5.Kummer.Forms.IndependentMarking
