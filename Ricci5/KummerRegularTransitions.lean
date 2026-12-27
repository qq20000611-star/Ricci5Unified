import Ricci5.KummerChartPresentation
import Ricci5.KummerHolomorphicCoordinates
import Ricci5.KummerResolutionMeasure

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! At a regular point each chart lifts locally to the flat universal cover.
Changing the choice of representative in the four-torus introduces at most
a simultaneous sign in both flat complex coordinates. -/
noncomputable section
open Set Function Filter Topology
namespace Ricci5.Kummer

namespace ChartIndex

def flat : ChartIndex → ComplexPlane → FlatQuotient
  | .window t => baseWindow t
  | .cap b side => flatParam b side

theorem flat_continuous (i : ChartIndex) : Continuous i.flat := by
  cases i with
  | window t =>
    exact continuous_quotient_mk'.comp (continuous_const.add (continuous_wrap.comp Hopf.continuous_pair))
  | cap b s => exact continuous_flatParam b s

theorem blowdown_param (i : ChartIndex) (p : i.domain) : blowdown (i.param p)=i.flat p := by
  cases i <;> rfl

end ChartIndex

/-- Two changes of coordinates at one point: from the chart into flat
displacements about a torus representative, and back from flat displacements. -/
structure RegularCoordinates (F : ComplexPlane → FlatQuotient) (p : ComplexPlane) where
  representative : Torus
  read : ComplexPlane → ComplexPlane
  write : ComplexPlane → ComplexPlane
  read_center : read p=0
  write_zero : write 0=p
  read_analytic : ContDiffAt ℂ ⊤ read p
  write_analytic : ContDiffAt ℂ ⊤ write 0
  read_projection : ∀ᶠ x in 𝓝 p, F x=quotientPoint (representative+periods (read x))
  write_projection : ∀ᶠ d in 𝓝 0, F (write d)=quotientPoint (representative+periods d)

namespace RegularCoordinates

theorem at_center {F p} (c : RegularCoordinates F p) : F p=quotientPoint c.representative := by
  simpa only [c.read_center,map_zero,add_zero] using c.read_projection.self_of_nhds

def window (t : Torus) (p : ComplexPlane) : RegularCoordinates (baseWindow t) p where
  representative := t+periods p
  read x := x-p
  write d := p+d
  read_center := sub_self _
  write_zero := add_zero _
  read_analytic := contDiffAt_id.sub contDiffAt_const
  write_analytic := contDiffAt_const.add contDiffAt_id
  read_projection := .of_forall fun x => by
    change quotientPoint (t+periods x)=_
    rw [map_sub]
    congr 1
    abel
  write_projection := .of_forall fun d => by
    change quotientPoint (t+periods (p+d))=_
    rw [map_add,add_assoc]

def cap (b : Tip) (s : Bool) (p : ComplexPlane) (hp : p.2≠0) :
    RegularCoordinates (flatParam b s) p := by
  let u := capLift s p.2 p
  have hu : lead s u≠0 := by
    dsimp only [u,capLift]
    rw [lead_flatPair,localRoot_center hp]
    exact root_ne_zero hp
  refine
    { representative := halfPeriod b+periods u
      read := fun q => capLift s p.2 q-u
      write := fun d => encodeFlat s (u+d)
      read_center := sub_self _
      write_zero := by rw [add_zero]; exact encode_capLift_center s hp
      read_analytic := (capLift_analytic s hp).sub contDiffAt_const
      write_analytic := ?_
      read_projection := ?_
      write_projection := ?_ }
  · have h : ContDiffAt ℂ ⊤ (encodeFlat s) (u+0) := by rw [add_zero]; exact encode_analytic s hu
    exact h.comp 0 (contDiffAt_const.add contDiffAt_id)
  · have hn := (isOpen_ne_fun continuous_snd (continuous_const (y:=(0:ℂ)))).mem_nhds hp
    filter_upwards [hn] with q hq
    rw [flatParam_capLift b s hp q hq,map_sub]
    congr 1
    abel
  · have hl : Continuous (lead s) := by cases s; exact continuous_fst; exact continuous_snd
    have hn := (isOpen_ne_fun (hl.comp (continuous_const.add continuous_id)) (continuous_const (y:=(0:ℂ)))).mem_nhds
      (show lead s (u+0)≠0 by simpa using hu)
    filter_upwards [hn] with d hd
    rw [flatParam_encode b s (u+d) hd,map_add,add_assoc]

end RegularCoordinates

def ChartIndex.regularCoordinates (i : ChartIndex) (p : i.domain) (hp : i.flat p ∈ regular) :
    RegularCoordinates i.flat p := by
  cases i with
  | window t => exact RegularCoordinates.window t p
  | cap b s => exact RegularCoordinates.cap b s p ((regular_iff_normal_ne_zero b s p).mp hp)

def signedIncrement (flip : Bool) (d : ComplexPlane) : ComplexPlane := if flip then -d else d

theorem signedIncrement_analytic (flip : Bool) : ContDiff ℂ ⊤ (signedIncrement flip) := by
  cases flip
  · exact contDiff_id
  · exact contDiff_id.neg

theorem exists_common_sign {t u : Torus} (h : quotientPoint t=quotientPoint u) :
    ∃ flip, ∀ d : ComplexPlane, quotientPoint (t+periods d)=quotientPoint (u+periods (signedIncrement flip d)) := by
  rcases (Quotient.exact h : signSetoid.r t u) with e|e
  · exact ⟨false,fun _ => by rw [e]; rfl⟩
  · refine ⟨true,fun d => Quotient.sound (Or.inr ?_)⟩
    change t+periods d= -(u+periods (-d))
    rw [e,map_neg,neg_add,neg_neg]

/-- Every overlap at a regular point is locally the composition of two
holomorphic coordinate germs and one of the two signs on the flat cover. -/
theorem regular_chart_formula (i j : ChartIndex) [Nonempty i.domain] [Nonempty j.domain]
    (p : i.domain) (q : j.domain) (he : i.param p=j.param q) (hr : i.flat p∈regular) (hr' : j.flat q∈regular) :
    ∃ flip, ContDiffAt ℂ ⊤ (j.chart ∘ i.chart.symm) p.val ∧
      (j.chart ∘ i.chart.symm) =ᶠ[𝓝 p.val] fun x =>
        (j.regularCoordinates q hr').write (signedIncrement flip ((i.regularCoordinates p hr).read x)) := by
  have hflat : i.flat p=j.flat q := by
    rw [←i.blowdown_param,←j.blowdown_param,he]
  let a := i.regularCoordinates p hr
  let b := j.regularCoordinates q hr'
  obtain ⟨flip,hsign⟩ := exists_common_sign (a.at_center.symm.trans (hflat.trans b.at_center))
  let d (x : ComplexPlane) := signedIncrement flip (a.read x)
  have d0 : d p=0 := by dsimp only [d]; rw [a.read_center]; cases flip <;> simp [signedIncrement]
  have hd : ContDiffAt ℂ ⊤ d p.val := (signedIncrement_analytic flip).contDiffAt.comp _ a.read_analytic
  have hw : ContDiffAt ℂ ⊤ (fun x => b.write (d x)) p.val := by
    apply ContDiffAt.comp (g:=b.write) (f:=d) p.val _ hd
    rw [d0]; exact b.write_analytic
  have hq : b.write (d p)=q.val := d0 ▸ b.write_zero
  have ht := hw.continuousAt.eventually_mem (j.domain_open.mem_nhds (hq.symm ▸ q.property))
  have hdlim : Tendsto d (𝓝 p.val) (𝓝 0) := d0 ▸ hd.continuousAt
  have hreg := (regular_open.preimage i.flat_continuous).mem_nhds hr
  suffices h : (j.chart ∘ i.chart.symm) =ᶠ[𝓝 p.val] fun x => b.write (d x) from
    ⟨flip,hw.congr_of_eventuallyEq h,h⟩
  filter_upwards [i.domain_open.mem_nhds p.property,ht,a.read_projection,hdlim.eventually b.write_projection,hreg]
    with x hx hy ha hb hxreg
  let v : i.domain := ⟨x,hx⟩
  let w : j.domain := ⟨b.write (d x),hy⟩
  have same : i.param v = j.param w := by
    apply eq_of_regular_blowdown
    · rw [i.blowdown_param]; exact hxreg
    · rw [i.blowdown_param,j.blowdown_param]
      exact ha.trans ((hsign (a.read x)).trans hb.symm)
  change j.chart (i.chart.symm v.val) = w.val
  rw [i.chart_symm_param v,same,j.chart_param]

theorem regular_chart_change (i j : ChartIndex) [Nonempty i.domain] [Nonempty j.domain]
    (p : i.domain) (q : j.domain) (he : i.param p=j.param q) (hr : i.flat p∈regular) :
    ContDiffAt ℂ ⊤ (j.chart ∘ i.chart.symm) p.val := by
  have h : j.flat q∈regular := by rwa [←j.blowdown_param,←he,i.blowdown_param]
  obtain ⟨_,hc,_⟩ := regular_chart_formula i j p q he hr h
  exact hc

end Ricci5.Kummer
