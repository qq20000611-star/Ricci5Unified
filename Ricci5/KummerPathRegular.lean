import Ricci5.KummerPathCross
import Ricci5.KummerClosedCovectorExact
import Ricci5.KummerConnected

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Function Set Filter Topology Metric
open scoped Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm Hopf PathLift
namespace Paths
variable {o : Resolved}

def project (x : C2) : Resolved := lift north (quotientPoint (periods x))

theorem project_continuous : ContinuousOn project freeCover := by
  have per : Continuous periods := continuous_wrap.comp complexCoordinates.symm.continuous
  have c := (show Continuous quotientPoint from continuous_quotient_mk').comp per
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (continuous_regular_lift north).comp
    ((c.comp (continuous_subtype_val (p:=fun x => x ∈ freeCover))).subtype_mk
      (fun x => show quotientPoint (periods x.val) ∈ regular from x.property))

theorem regular_sheet (o : Resolved) : ∃ s : C2 → Sheet o, Lifts project s freeCover := by
  let D := (freePlane ×ˢ (univ : Set ℂ)) ∪ (univ ×ˢ freePlane)
  have m : MapsTo latticeChange.symm D freeCover := by
    rw [freeCover_cross]
    exact mapsTo_image _ _
  obtain ⟨s,h⟩ := PathLift.cross o freePlane_open freePlane_connected
    (project_continuous.comp latticeChange.symm.continuous.continuousOn m)
  have n : MapsTo latticeChange freeCover D := by
    rw [freeCover_cross]
    rintro _ ⟨z,hz,rfl⟩
    rwa [latticeChange.apply_symm_apply]
  refine ⟨s ∘ latticeChange,?_⟩
  apply (h.comp freeCover_open latticeChange.continuous.continuousOn n).congr
    freeCover_open _ (fun _ _ => rfl)
  intro x _
  simp

theorem project_eq {x z : C2} (e : quotientPoint (periods z) = quotientPoint (periods x)) :
    project z = project x := congrArg (lift north) e

theorem reflected {p : C2} (hp : periods p = 0) (z : C2) :
    quotientPoint (periods (p-z)) = quotientPoint (periods z) := by
  rw [map_sub,hp,zero_sub]
  exact Quotient.sound (Or.inr rfl : signSetoid.r _ _)

theorem reflection_of_one {s : C2 → Sheet o} (hs : Lifts project s freeCover)
    {p : C2} (hp : periods p = 0) {x : C2} (hx : x ∈ freeCover) (e : s (p-x) = s x)
    {y : C2} (hy : y ∈ freeCover) : s (p-y) = s y := by
  have m : MapsTo (fun z => p-z) freeCover freeCover := by
    intro z hz
    change quotientPoint (periods (p-z)) ∈ regular
    rw [reflected hp]
    exact hz
  have k : Lifts project (fun z => s (p-z)) freeCover := by
    apply (hs.comp freeCover_open (continuous_const.sub continuous_id).continuousOn m).congr
      freeCover_open _ (fun _ _ => rfl)
    exact fun z _ => project_eq (reflected hp z)
  exact k.unique hs (by rw [inter_self]; exact freeCover_connected.isPreconnected)
    ⟨hx,hx⟩ e ⟨hy,hy⟩

end Paths
end Ricci5.Kummer.Forms.IndependentMarking
