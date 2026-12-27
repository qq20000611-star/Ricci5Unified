import Ricci5.KummerOrbitSliceEval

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
local instance instDiskUniformTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {r R a : ℝ} {S : Set Labels} {B : Labels → C2 → Two}

def DiskUniform (S : Set Labels) (r : ℝ) (B : Labels → C2 → Two) : Prop :=
  ∃ Y : Labels → DiskContinuous r, ContDiffOn ℝ ∞ Y S ∧
    ∀ u ∈ S, ∀ x : ↥(closedBall (0:C2) r), (x:C2) ∈ ball 0 r → Y u x = B u x

theorem disk_jet_cut (op : IsOpen S)
    {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ) (sup : tsupport χ ⊆ closedBall (0:C2) R)
    (sm : ∀ u ∈ S, ∀ x ∈ closedBall (0:C2) R, ContDiffAt ℝ ∞ (B u) x)
    (h : ∀ l, DiskSmooth S R (fun u => jetList l (B u))) (l : List C2) :
    DiskSmooth S R (fun u => jetList l (χ • B u)) := by
  induction l generalizing χ B with
  | nil => exact (h []).cut op hc
  | cons v l ih =>
    let ψ := fun x => fderiv ℝ χ x v
    have dc : ContDiff ℝ ∞ ψ := (hc.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
    have ds : tsupport ψ ⊆ closedBall (0:C2) R :=
      (tsupport_fderiv_apply_subset ℝ (f:=χ) v).trans sup
    have db : ∀ u ∈ S, ∀ x ∈ closedBall (0:C2) R, ContDiffAt ℝ ∞ (directionalTwo v (B u)) x :=
      fun u hu x hx => jet_smooth [v] (sm u hu x hx)
    have q := ih hc sup db (fun k => h (v::k))
    apply (q.add (ih dc ds sm h)).congr
    intro u hu x hx
    have f : along v (χ • B u) = χ • directionalTwo v (B u) + ψ • B u :=
      directional_cut hc sup (sm u hu) v
    rw [jetList,f,jet_add l (hc.contDiffAt.smul (db u hu x hx)) (dc.contDiffAt.smul (sm u hu x hx))]

theorem disk_uniform_of_ltwo (op : IsOpen S) (rp : 0 < r) (lt : r < R)
    (sm : ∀ u ∈ S, ∀ x ∈ closedBall (0:C2) R, ContDiffAt ℝ ∞ (B u) x)
    (h : ∀ l, DiskSmooth S R (fun u => jetList l (B u))) :
    DiskUniform S r B := by
  let χ : ContDiffBump (0:C2) := ⟨r,R,rp,lt⟩
  have hc : ContDiff ℝ ∞ (χ : C2 → ℝ) := χ.contDiff
  have sup : tsupport (χ : C2 → ℝ) ⊆ closedBall (0:C2) R := χ.tsupport_eq.subset
  let F := fun u => (χ : C2 → ℝ) • B u
  have reg (u) (hu : u ∈ S) : ContDiff ℝ ∞ (F u) := (mixed_cut_regular [] hc sup (sm u hu)).1
  have cp (u) (_ : u ∈ S) : tsupport (F u) ⊆ closedBall (0:C2) R :=
    (tsupport_smul_subset_left (f:=(χ : C2 → ℝ)) (g:=B u)).trans sup
  have ex (u) (hu : u ∈ S) : ∃ Y : DiskContinuous r,
      ∀ x : ↥(closedBall (0:C2) r), Y x = F u x :=
    ⟨⟨_,(reg u hu).continuous.comp continuous_subtype_val⟩,fun _ => rfl⟩
  choose! Y e using ex
  refine ⟨Y,slice_graph_smooth op reg cp (fun l _ => disk_jet_cut op hc sup sm h l) e,?_⟩
  intro u hu x _
  rw [e u hu x]
  change χ x • B u x = _
  rw [χ.one_of_mem_closedBall x.property,one_smul]

theorem disk_uniform_jets (op : IsOpen S) (rp : 0 < r) (lt : r < R)
    (sm : ∀ u ∈ S, ∀ x ∈ ball (0:C2) R, ContDiffAt ℝ ∞ (B u) x)
    (h : ∀ n, DiskOrder S R n B) (l : List C2) :
    DiskUniform S r (fun u => jetList l (B u)) := by
  obtain ⟨t,rt,ht⟩ := exists_between lt
  apply disk_uniform_of_ltwo op rp rt
    (fun u hu x hx => jet_smooth _ (sm u hu x (closedBall_subset_ball ht hx)))
  intro k
  have q := h _ (l++k) le_rfl t ⟨rp.trans rt,ht⟩
  simp only [jet_append] at q
  exact q

end Ricci5.Kummer.Forms.IndependentMarking
