import Ricci5.KummerPathReflection

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Function Set Filter Topology Metric
open scoped Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm Hopf PathLift
namespace Paths
variable {o : Resolved}
open private mk_neg from Ricci5.KummerTorusWeightLimit

theorem sheet_invariant {f : C2 → Sheet o}
    (hf : Lifts project f freeCover) {x z : C2} (hx : x ∈ freeCover)
    (he : quotientPoint (periods z) = quotientPoint (periods x)) : f z = f x := by
  rcases (Quotient.exact he : signSetoid.r (periods z) (periods x)) with h|h
  · have hn : -x ∈ freeCover := by
      change quotientPoint (periods (-x)) ∈ regular
      rw [map_neg,mk_neg]; exact hx
    have e := reflection hf (p:=z-x) (by rw [map_sub,h,sub_self]) hn
    have en := reflection hf (p:=0) (map_zero _) hx
    rw [zero_sub] at en
    rwa [sub_neg_eq_add,sub_add_cancel,en] at e
  have e := reflection hf (p:=z+x) (by rw [map_add,h,neg_add_cancel]) hx
  rwa [add_sub_cancel_right] at e


theorem descend (o : Resolved) :
    ∃ g : Resolved → Sheet o, Lifts id g (blowdown ⁻¹' regular) := by
  obtain ⟨f,hf⟩ := regular_sheet o
  have rep (y : Resolved) : ∃ x, quotientPoint (periods x) = blowdown y := by
    obtain ⟨t,ht⟩ := Quotient.exists_rep (blowdown y)
    obtain ⟨x,rfl⟩ := period_surjective t
    exact ⟨x,ht⟩
  choose r hr using rep
  let g := fun y => f (r y)
  refine ⟨g,?_⟩
  intro y hy
  let x := r y
  let t := periods x
  let i := ChartIndex.window t
  have hrep : quotientPoint t = blowdown y := hr y
  have hx : x ∈ freeCover := show quotientPoint t ∈ regular by rwa [hrep]
  let p : i.domain := ⟨0,window_origin hx⟩
  have hp : i.param p = y := by
    apply eq_of_regular_blowdown (x:=i.param p) (y:=y) (window_regular t p)
    change quotientPoint (t + periods 0) = blowdown y
    rw [map_zero,add_zero,hrep]
  let F : SurfaceFrame y := ⟨i,p,hp⟩
  let : Nonempty i.domain := ⟨p⟩
  let w := fun z => x + i.chart z
  have section_prop : ∀ z ∈ i.chart.source,
      quotientPoint (periods (w z)) = blowdown z ∧ blowdown z ∈ regular := by
    intro z hz
    obtain ⟨q,rfl⟩ := i.source_rep hz
    refine ⟨?_,window_regular t q⟩
    unfold w
    rw [i.chart_param,map_add]
    rfl
  have maps : MapsTo w i.chart.source freeCover := by
    intro z hz
    change quotientPoint (periods (w z)) ∈ regular
    rw [(section_prop z hz).1]
    exact (section_prop z hz).2
  have cont : ContinuousOn w i.chart.source :=
    continuousOn_const.add i.chart.continuousOn
  apply (hf.comp i.chart.open_source cont maps).local_congr F.in_source
  · filter_upwards [i.chart.open_source.mem_nhds F.in_source] with z hz
    change lift north (quotientPoint (periods (w z))) = z
    rw [(section_prop z hz).1,lift_regular_inverse z (section_prop z hz).2]
  · filter_upwards [i.chart.open_source.mem_nhds F.in_source] with z hz
    exact (sheet_invariant hf (maps hz) ((hr z).trans (section_prop z hz).1.symm)).symm

end Paths
end Ricci5.Kummer.Forms.IndependentMarking
