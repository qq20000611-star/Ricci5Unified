import Ricci5.KummerOrbitDiskParam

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
local instance instDiskJointTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {r : ℝ} {S : Set Labels} {B : Labels → C2 → Two}

def DiskTower (S : Set Labels) (r : ℝ) (B : Labels → C2 → Two) : Prop :=
  ∀ l : List C2, DiskUniform S r (fun u => jetList l (B u)) ∧
    ∀ u ∈ S, DifferentiableOn ℝ (jetList l (B u)) (ball 0 r)

theorem DiskTower.dir (h : DiskTower S r B) (v : C2) :
    DiskTower S r (fun u => along v (B u)) := fun l => h (v::l)

theorem DiskTower.param (h : DiskTower S r B) (op : IsOpen S) (p : Labels) :
    DiskTower S r (diskParam p B) := by
  have ex (l : List C2) (u) (hu : u ∈ S) (x) (hx : x ∈ ball (0:C2) r) :=
    (h l).1.exchange op (h l).2 (fun v => by
      simpa only [jet_append,jetList] using (h (l++[v])).1) hu p hx
  have eq (l : List C2) (u) (hu : u ∈ S) :
      EqOn (jetList l (diskParam p B u)) (diskParam p (fun t => jetList l (B t)) u)
        (ball 0 r) := by
    induction l using List.reverseRecOn with
    | nil => intro x hx; rfl
    | append_singleton l v ih =>
      intro x hx
      simp only [jet_append,jetList]
      exact (DFunLike.congr_fun (ih.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)).fderiv_eq v).trans
        ((ex l u hu x hx).2 v)
  intro l
  obtain ⟨Y,c,e⟩ := (h l).1.param op p
  refine ⟨⟨Y,c,fun u hu x hx => (e u hu x hx).trans (eq l u hu hx).symm⟩,?_⟩
  intro u hu
  exact DifferentiableOn.congr (fun x hx => (ex l u hu x hx).1.differentiableWithinAt) (eq l u hu)

theorem DiskTower.cOne (h : DiskTower S r B) (op : IsOpen S) :
    ContDiffOn ℝ 1 (fun z : Labels × C2 => B z.1 z.2) (S ×ˢ ball 0 r) := by
  apply joint_cOne (op.prod isOpen_ball) B
  · intro z hz
    refine ⟨(((h []).1.slice hz.2).contDiffAt (op.mem_nhds hz.1)).differentiableAt (by simp),?_⟩
    apply continuousAt_clm_apply.mpr
    intro p
    exact (h.param op p []).1.continuous.continuousAt ((op.prod isOpen_ball).mem_nhds hz)
  · intro z hz
    exact ((h []).2 _ hz.1).differentiableAt (isOpen_ball.mem_nhds hz.2)
  · have c : ContinuousOn (fun a : Labels × C2 => fderiv ℝ (B a.1) a.2) (S ×ˢ ball 0 r) :=
      continuousOn_clm_apply.mpr fun v => (h [v]).1.continuous
    apply ((continuousMultilinearCurryFin1 ℝ C2 Two).symm.continuous.comp_continuousOn c).congr
    intro z _
    apply (continuousMultilinearCurryFin1 ℝ C2 Two).eq_symm_apply.mpr
    apply ContinuousLinearMap.ext
    intro v
    exact iteratedFDeriv_one_apply (𝕜:=ℝ) (f:=B z.1) (x:=z.2) (fun _ => v)


theorem DiskTower.joint (h : DiskTower S r B) (op : IsOpen S) :
    ContDiffOn ℝ ∞ (fun z : Labels × C2 => B z.1 z.2) (S ×ˢ ball 0 r) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing B with
  | zero => rw [Nat.cast_zero,contDiffOn_zero]; exact (h []).1.continuous
  | succ n ih =>
    let f := fun z : Labels × C2 => B z.1 z.2
    have diff (z) (hz : z ∈ S ×ˢ ball (0:C2) r) : DifferentiableAt ℝ f z :=
      ((h.cOne op).contDiffAt ((op.prod isOpen_ball).mem_nhds hz)).differentiableAt one_ne_zero
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (op.prod isOpen_ball)]
    refine ⟨fun z hz => (diff z hz).differentiableWithinAt,by simp,?_⟩
    apply contDiffOn_clm_apply.mpr
    rintro ⟨p,v⟩
    apply ((ih (h.param op p)).add (ih (h.dir v))).congr
    rintro ⟨u,x⟩ hx
    have i : HasFDerivAt (fun y => (u,y)) (ContinuousLinearMap.inr ℝ Labels C2) x :=
      (hasFDerivAt_const u x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
    have j : HasFDerivAt (fun a => (a,x)) (ContinuousLinearMap.inl ℝ Labels C2) u :=
      (hasFDerivAt_id (𝕜:=ℝ) u).prodMk (hasFDerivAt_const x u)
    have e : along v (B u) x = fderiv ℝ f (u,x) (0,v) :=
      DFunLike.congr_fun (((diff (u,x) hx).hasFDerivAt.comp x i).fderiv) v
    have g : diskParam p B u x = fderiv ℝ f (u,x) (p,0) :=
      by
        change fderiv ℝ (f ∘ fun a => (a,x)) u p = _
        exact DFunLike.congr_fun (((diff (u,x) hx).hasFDerivAt.comp u j).fderiv) p
    change fderiv ℝ f (u,x) (p,v) = diskParam p B u x + along v (B u) x
    rw [e,g,←map_add]
    simp

end Ricci5.Kummer.Forms.IndependentMarking
