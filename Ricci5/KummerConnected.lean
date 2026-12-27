import Ricci5.KummerTopologicalAtlas
import Mathlib.Topology.Connected.Clopen

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Connected fibres of the closed blowdown give connectedness of the compact
replacement; its affine atlas then gives path connectedness. -/
noncomputable section
open Set Function Topology
namespace Ricci5.Kummer
open Hopf

private theorem sphere_two_images :
    {v : Ray | size v=1} = range fromSlope ∪ range (fun s => orient true (fromSlope s)) := by
  ext v
  constructor
  · intro hv
    by_cases hn : 1+v 0≠0
    · exact Or.inl ⟨slope v,fromSlope_slope hv hn⟩
    · have hs : 1+orient true v 0≠0 := by change 1+ -(v 0)≠0; push_neg at hn; linarith
      refine Or.inr ⟨slope (orient true v),?_⟩
      change orient true (fromSlope (slope (orient true v))) = v
      rw [fromSlope_slope ((orient_size true v).trans hv) hs,orient_twice]
  · rintro (⟨s,rfl⟩|⟨s,rfl⟩)
    · exact size_fromSlope s
    · exact (orient_size _ _).trans (size_fromSlope s)

instance sphereConnected : ConnectedSpace Sphere := by
  apply isConnected_iff_connectedSpace.mp
  change IsConnected {v : Ray | size v=1}
  rw [sphere_two_images]
  apply IsConnected.union _ (isConnected_range continuous_fromSlope)
    (isConnected_range ((continuous_orient true).comp continuous_fromSlope))
  refine ⟨fromSlope 1,⟨1,rfl⟩,1,?_⟩
  change swapRay (fromSlope 1)=fromSlope 1
  ext i
  fin_cases i <;> norm_num [swapRay,fromSlope]

theorem blowdown_fibres_connected (p : FlatQuotient) : IsConnected (blowdown ⁻¹' {p}) := by
  by_cases hr : p∈regular
  · have he : blowdown ⁻¹' {p} = {lift north p} := by
      ext y
      constructor
      · intro h
        change blowdown y=p at h
        exact (show y=lift north p by rw [←h,lift_regular_inverse y (h.symm ▸ hr)])
      · intro h
        change y=lift north p at h
        rw [h]; exact rfl
    rw [he]
    exact isConnected_singleton
  · obtain ⟨b,rfl⟩ : p∈range tipPoint := not_not.mp hr
    have he : blowdown ⁻¹' {tipPoint b} = range (bolt b) := by
      ext y
      constructor
      · intro h; exact (bolt_fibre_inverse b y h).exists
      · rintro ⟨v,rfl⟩; rfl
    rw [he]
    exact isConnected_range (continuous_bolt b)

instance resolvedConnected : ConnectedSpace Resolved := by
  apply connectedSpace_iff_univ.mpr
  have hq := IsQuotientMap.of_surjective_continuous blowdown_surjective continuous_blowdown
  have h := hq.isCoinducing.isConnected_preimage_of_isClosed blowdown_fibres_connected isClosed_univ
    (isConnected_univ (α:=FlatQuotient))
  simpa only [preimage_univ] using h

instance resolvedPathConnected : PathConnectedSpace Resolved := by
  letI := ChartedSpace.locPathConnectedSpace (ℂ × ℂ) Resolved
  exact pathConnectedSpace_iff_connectedSpace.mpr resolvedConnected
end Ricci5.Kummer
