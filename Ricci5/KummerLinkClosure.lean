import Ricci5.KummerLinkRate

/-! Closure under bounded angular approximation. A common integrable envelope for the numerator divided by sin θ and the wedge product suffices. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


def wedge (u : Form) := dot u (exterior u)

theorem dominated_link {ι : Type*} (s : ℕ → Finset ι) (w : ℕ → ι → Wave)
    (hs : ∀ k, SeriesOK (s k) (w k)) (u : Form) (G : Angle → ℝ)
    (hi : IntegrableOn G box)
    (bound : ∀ k, ∀ z ∈ box, |wedge (form (s k) (w k)) z| ≤ G z ∧
      density (form (s k) (w k)) z ≤ G z)
    (conv : ∀ z ∈ box, ∀ i, Tendsto (fun k => form (s k) (w k) i z) atTop (𝓝 (u i z)) ∧
      Tendsto (fun k => exterior (form (s k) (w k)) i z) atTop (𝓝 (exterior u i z))) :
    IntegrableOn (density u) box ∧ |integral (wedge u)| ≤ integral (density u) := by
  let v := fun k => form (s k) (w k)
  have me (k) := (density_int (s k) (w k) (hs k)).aestronglyMeasurable
  have mh (k) : AEStronglyMeasurable (wedge (v k)) (volume.restrict box) :=
    (cont_dot (form_cont (s k) (w k)) (exterior_cont (s k) (w k))).aestronglyMeasurable
      measurable_box
  have bh (k) : ∀ᵐ z ∂volume.restrict box, ‖wedge (v k) z‖ ≤ G z := by
    filter_upwards [ae_restrict_mem measurable_box] with z hz
    exact (Real.norm_eq_abs _).trans_le (bound k z hz).1
  have be (k) : ∀ᵐ z ∂volume.restrict box, ‖density (v k) z‖ ≤ G z := by
    filter_upwards [ae_restrict_mem measurable_box] with z hz
    rw [Real.norm_of_nonneg (density_pos (v k) z.1 hz.1 z.2)]
    exact (bound k z hz).2
  have lh : ∀ᵐ z ∂volume.restrict box,
      Tendsto (fun k => wedge (v k) z) atTop (𝓝 (wedge u z)) := by
    filter_upwards [ae_restrict_mem measurable_box] with z hz
    have h (i) := (conv z hz i).1.mul (conv z hz i).2
    exact ((h 0).add (h 1)).add (h 2)
  have le : ∀ᵐ z ∂volume.restrict box,
      Tendsto (fun k => density (v k) z) atTop (𝓝 (density u z)) := by
    filter_upwards [ae_restrict_mem measurable_box] with z hz
    have h (i) := (conv z hz i).2
    exact ((((h 0).pow 2).add (((h 1).pow 2).const_mul (sin z.1 ^ 2))).add
      (((h 2).add ((h 1).const_mul (cos z.1))).pow 2)).div_const (sin z.1)
  have h := tendsto_integral_of_dominated_convergence G mh hi bh lh
  have e := tendsto_integral_of_dominated_convergence G me hi be le
  refine ⟨?_, le_of_tendsto_of_tendsto' h.abs e (fun k => link_estimate _ _ (hs k))⟩
  apply hi.mono' (aestronglyMeasurable_of_tendsto_ae _ me le)
  filter_upwards [le, ae_all_iff.mpr be] with z hz hb
  exact le_of_tendsto hz.norm (Eventually.of_forall hb)


end Ricci5.EguchiHanson.Link.Mode
