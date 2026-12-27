import Ricci5.KummerWardExterior

/-! # Undoing the anisotropic frame in a resolved chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Ward

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
open Convey (Expanded Zone)
variable [FlatShape] {L : Setup} {c M l T : ℝ} {a : Stage L} {z : Y}
    {P : FiveManifold} {t r u : ℝ} {x : E} {j : J} {U V F : Tensor}
open Lens (zoom inspect)
open Pond (read states)
variable {I : Type*} {p : Ultrafilter I} {d : Filter I} {v : I → Tensor}
    {f : I → Field} {α : ℝ} {A B : Site} {y : E}

namespace Available
variable (h : Available d a c M v)
include h

theorem carry (q : Core a) (j : J) :
    JetBound d a.T L.p.α (fun i => CapLens.carry q.mass q.b q.d (v i) j) (q.t,q.origin) :=
  inspect_jet q.admits a.cut.pos L.p.holder (q.gain_pos c)
    (h.central (.inr q) j ⟨Weighted.sub _ q.admits.mark,by simp⟩)

theorem raw (q : Core a) (j : J) :
    JetBound d a.T L.p.α (fun i => CapLens.slice q.b q.d (v i) j)
      (q.t,frame q.mass q.origin) := by
  let D := frame q.mass⁻¹
  let U := fun i l (y : Y) => CapLens.carry q.mass q.b q.d (v i) l (y.1,D y.2)
  have g (l : J) : JetBound d a.T L.p.α (fun i => U i l) (q.t,frame q.mass q.origin) := by
    apply spatial (z:=(q.t,frame q.mass q.origin)) (φ:=D) a.cut.pos L.p.holder D.contDiff.contDiffAt
    change JetBound _ _ _ _ (q.t,frame q.mass⁻¹ (frame q.mass q.origin))
    rw [CapLens.inverse q.positive]
    exact h.carry q l
  have e : (frame q.mass).comp D = ContinuousLinearMap.id ℝ E := by
    ext x : 1
    simpa only [inv_inv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using
      CapLens.inverse (inv_pos.mpr q.positive) x
  apply (view_jet (F:=U) a.cut.pos L.p.holder
    (tendsto_const_nhds (x:=D) : Tendsto (fun _ : I => D) d (𝓝 D)) g j).congr
  filter_upwards with y
  change assign D (live (CapLens.carry q.mass q.b q.d (v y.1)) (y.2.1,D y.2.2)) j = _
  rw [carry_at,←assign_comp,e,assign_id]
  have k : frame q.mass (D y.2.2) = y.2.2 := DFunLike.congr_fun e _
  change CapLens.slice _ _ _ j (y.2.1,frame q.mass (D y.2.2)) = _
  rw [k]

theorem affine (q : Core a) {u : Arc} (m : q.u ∈ u.map.target) :
    LocalJets d a.T L.p.α v (CapRead.site q.b q.d u) q.t
      (CapRead.realPoint q.b q.d (CapScale.dilate q.mass q.p) q.u) := by
  let A := CapRead.site q.b q.d u
  let y := ProductAtlas.flat (CapScale.dilate q.mass q.p,q.u)
  have g : y ∈ A.chart.target :=
    CapRead.place _ _ (CapLens.inner q.positive q.small.le (q.bound.trans (by norm_num))) m
  have e : frame q.mass q.origin = y := frame_at q.positive q.p q.u
  intro j
  rw [←CapRead.realPoint_eq q.b q.d u,A.chart.right_inv g]
  have r := h.raw q j
  rw [e] at r
  apply r.congr
  have b : Tendsto (fun p : I × Y => p.2.2) (joint d a.T (q.t,y)) (𝓝 y) :=
    continuousAt_snd.tendsto.comp (joint_snd.mono_right nhdsWithin_le_nhds)
  filter_upwards [b.eventually (A.chart.open_target.mem_nhds g)] with p n
  change p.2.2 ∈ A.chart.target at n
  rw [Site.target] at n
  exact congrFun (CapLens.agree (b:=q.b) (d:=q.d) (a:=u)
    (x:=p.2.2) (by rw [←CapRead.site_target u q.b q.d]; exact n.1) n.2 (v p.1) p.2.1) j

end Available

end Ricci5.Ward
