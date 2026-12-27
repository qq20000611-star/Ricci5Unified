import Ricci5.KummerEpochShift

/-! # The time derivative and the full parabolic class under translation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Epoch

open Kummer.AxisHeat AtlasHeat Parametrix
variable {T S α τ : ℝ} {z y : Y} {F G : Field}

namespace Interior
variable (m : Interior T S τ z)
include m

theorem derivative (d : Smooth S F (move τ z)) :
    HasDerivAt (fun t => read τ F (t,z.2)) (rate S F (move τ z)) z.1 := by
  have k : Icc 0 S ∈ 𝓝 (z.1+τ) := Icc_mem_nhds m.old.1 m.old.2
  have b : DifferentiableAt ℝ (fun t => F (t,z.2)) (z.1+τ) := d.time.differentiableAt k
  have a := b.hasDerivAt.comp z.1 ((hasDerivAt_id' z.1).add_const τ)
  rw [mul_one] at a
  simp only [rate,move,derivWithin_of_mem_nhds k]
  exact a

theorem smooth (d : Smooth S F (move τ z)) : Smooth T (read τ F) z :=
  ⟨d.space,(m.derivative d).differentiableAt.differentiableWithinAt⟩

theorem rate_eq (d : Smooth S F (move τ z)) : rate T (read τ F) z = rate S F (move τ z) := by
  rw [rate,derivWithin_of_mem_nhds (Icc_mem_nhds m.current.1 m.current.2)]
  exact (m.derivative d).deriv

theorem second (d : Second S α F (move τ z)) : Second T α (read τ F) z := by
  have h := m.maps.eventually d.smooth
  refine ⟨(m.nearby.and h).mono fun _ v => v.1.smooth v.2,
    m.first d.value,fun i => m.first (d.space i),?_⟩
  apply (m.near d.time).congr
  filter_upwards [m.nearby,h] with y b c using (b.rate_eq c).symm

end Interior

end Ricci5.Epoch
