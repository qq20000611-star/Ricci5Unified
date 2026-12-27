import Ricci5.KummerOutsideSmooth

/-! # Localizing a periodic drive away from the exceptional curves -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

variable {R D : J → Field} {j : J} {z : Y}

theorem invariant {x y : E} (e : x-y ∈ Outer.periods Outer.angles) : ρ x = ρ y := by
  rw [←Outer.cell_periods Outer.aligned] at e
  have k := Outer.physical.periodic e y
  rwa [add_sub_cancel] at k

theorem same_radius (e : foot x = foot y) : ρ x = ρ y := by
  have d : ρ (x+axisPt (y 0 - x 0)) = ρ y := by
    apply invariant
    apply same
    · simp [axisPt,AxisHeat.e]
    rw [foot_add,foot_axis,add_zero,e]
  exact (Outer.physical.axial _ _).symm.trans d

theorem even (x : E) : ρ (reflect x) = ρ x := Outer.physical.even x
theorem opposite (x : E) : ρ (-x) = ρ x :=
  (same_radius (show foot (-x) = foot (reflect x) by rw [foot_neg,foot_reflect])).trans (even x)

theorem radial (m : quotientPoint (foot x) = quotientPoint (foot y)) : ρ x = ρ y := by
  rcases (Quotient.exact m : signSetoid.r (foot x) (foot y)) with h|h
  · exact same_radius h
  exact (same_radius (show foot x = foot (-y) by rw [foot_neg,h])).trans (opposite y)

theorem surrounds (d : 0 < r) (h : blowdown P.1 ∉ Kummer.regular) :
    ∀ᶠ Q in 𝓝 P, ∀ x : E, project x = Q → ρ x < r := by
  obtain ⟨b,e⟩ := not_not.mp h
  obtain ⟨v,m⟩ := wrap_surjective (halfPeriod b)
  let z := fun i => ProductLattice.join 0 i
  have y (i : Hopf.Source) : foot (z i) = wrap i := by simp only [foot,z,ProductLattice.tail_join]
  have f : ρ (z v) = 0 := by rw [zero,y,m,neg_halfPeriod]
  have k : Continuous z := (Outer.xyz.symm.continuous.comp (continuous_const.prodMk continuous_id'))
  have n : ∀ᶠ i in 𝓝 v, ρ (z i) < r :=
    (Outer.physical.radius.cont.comp k).continuousAt.eventually (gt_mem_nhds (by exact f.trans_lt d))
  have q := (quotientPoint_open.comp wrap_open).image_mem_nhds n
  change _ ∈ 𝓝 (quotientPoint (wrap v)) at q
  rw [m,show quotientPoint (halfPeriod b) = blowdown P.1 from e] at q
  filter_upwards [(continuous_blowdown.comp continuous_fst).continuousAt.tendsto.eventually
    (show ∀ᶠ w in 𝓝 (blowdown P.1), w ∈ (quotientPoint ∘ wrap) '' {i | ρ (z i) < r} from q)] with Q g
  rintro x rfl
  obtain ⟨i,h,l⟩ := g
  change quotientPoint (wrap i) = quotientPoint (foot x) at l
  rw [← y] at l
  exact (radial l).symm.trans_lt h

end Ricci5.Outside
