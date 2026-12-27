import Ricci5.KummerA2TailData

/-! # The annular Hölder bound for pairs close compared with the radius -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {r : Radius} {s : Collar} {T a θ M h : ℝ} {F : Field} {z y : Y}

theorem Tail.close (f : Tail r s T a θ M F) (x : z ∈ slab T) (t : y ∈ slab T)
    (p : 0 < h) (j : Near z y h) (d : h ≤ s.part * r.ρ z.2) :
    |F y-F z| ≤ wall s a θ * M * (r.ρ z.2)^(1+θ-a) * h^a := by
  have n := r.nn z.2
  have u : 0 < r.ρ z.2 := pos_of_mul_pos_right (p.trans_le d) s.part_pos.le
  have v := s.outer
  have m := f.nn
  rcases le_total (r.ρ z.2) s.δ₀ with g|g
  · have l := d.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) n)
    apply (f.localOsc z x u g ⟨x,Near.refl z (mul_pos s.width u).le⟩
      ⟨t,j.mono l⟩ p j).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left m (wall_one _ _ _)) (by positivity)) (by positivity)
  have e := d.trans (mul_le_mul_of_nonneg_right s.half n)
  have k := r.shift j.symm
  have w : s.δ₀/2 ≤ r.ρ z.2 := by linarith
  have b : s.δ₀/2 ≤ r.ρ y.2 := by linarith
  apply (f.farOsc ⟨x,w⟩ ⟨t,b⟩ p j).trans
  exact mul_le_mul_of_nonneg_right (pay (by positivity) w f.exp.weight
    (le_add_of_nonneg_left (by positivity)) m) (by positivity)

theorem separate (s : Collar) (d : s.part * r.ρ z.2 ≤ h) :
    r.ρ z.2 + h ≤ (s.part⁻¹ + 1)*h := by
  rw [add_mul,one_mul]
  exact add_le_add_left ((le_inv_mul_iff₀ s.part_pos).mpr d) _

theorem source_split {x : ℝ} (p : 0 < x) (θ a : ℝ) : x^(1+θ) = x^(1+θ-a)*x^a := by
  rw [←Real.rpow_add p,sub_add_cancel]

end Ricci5.Kummer.AxisHeat
