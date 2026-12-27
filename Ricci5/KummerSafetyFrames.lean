import Ricci5.KummerSafetyModel

/-! # Transport of positivity between the rescaled observations and site fibres -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Safety

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration ρ component project)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open BaseMetric (Definite)
open Microscope (Focus)
variable {L : Setup} [FlatShape] {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {P : FiveManifold} {A : Site}
    {I : Type*} {d : Filter I} {p : Ultrafilter ℕ}

open BaseMetric (reference)
open CapRead (realPoint site)
open CapScale (dilate)

def sum (a : Stage L) (U : Tensor) := reference fits a.path + U

def allAt (a : Stage L) (U : Tensor) (t : ℝ) (P : FiveManifold) :=
  ∀ A : Site, P ∈ A.chart.source → Definite (A.pick P (sum a U (t,P)))

theorem lift (h : P ∈ A.chart.source) (p : Definite (A.pick P (sum a U (t,P)))) :
    allAt a U t P := by
  intro B b
  have k := BaseMetric.change_pos (Site.arrow b h) p
  change Definite (assign (B.jac A P) _) at k
  rwa [←Site.pick_convert b h,LinearEquiv.symm_apply_apply] at k

theorem from_far (q : Probe a) (e : Definite (farBase q + far q U)) :
    allAt a U q.t (project q.x) := by
  obtain ⟨B,x,b⟩ := Outside.reader q.valid.regular
  apply lift b.mem
  rw [sum,Pi.add_apply,map_add]
  unfold farBase far at e
  rw [b.read,←b.live_eq,b.frame_eq,b.read,←b.live_eq,b.frame_eq] at e
  exact e

omit [FlatShape] in
theorem pull_back {D : E ≃L[ℝ] E} {h : Fibre} (e : Definite (assign D.toContinuousLinearMap h)) :
    Definite h := by
  intro x n
  have k := e _ ((map_ne_zero_iff _ D.symm.injective).mpr n)
  rwa [assign_value,ContinuousLinearEquiv.coe_coe,D.apply_symm_apply] at k

theorem cap_read (q : Core a) (U : Tensor) {b : Arc} (e : q.u ∈ b.map.target) :
    cap q U = assign (CapLens.frame q.mass)
      ((site q.b q.d b).pick (realPoint q.b q.d (dilate q.mass q.p) q.u)
        (U (q.t,realPoint q.b q.d (dilate q.mass q.p) q.u))) := by
  have p := CapLens.inner q.positive q.small.le (q.bound.trans (by norm_num))
  rw [cap,CapLens.carry_at,AtlasHeat.change]
  change assign _ (live _ (q.t,CapLens.frame q.mass (flat (q.mass • q.p,q.u)))) = _
  rw [CapLens.frame_at q.positive]
  have v := CapLens.agree (b:=q.b) (d:=q.d) (x:=flat (dilate q.mass q.p,q.u))
    (by simpa only [BaseMetric.lateral,flat.symm_apply_apply] using p)
    (a:=b) (by simpa only [BaseMetric.height,flat.symm_apply_apply] using e) U q.t
  rw [v]
  apply congrArg (assign (CapLens.frame q.mass))
  funext j
  change (site q.b q.d b).pick ((site q.b q.d b).chart.symm (flat (dilate q.mass q.p,q.u)))
    (U (q.t,(site q.b q.d b).chart.symm (flat (dilate q.mass q.p,q.u)))) j = _
  rw [CapRead.realPoint_eq]

end Ricci5.Safety
