import Ricci5.KummerCapacityCharts
import Ricci5.KummerRoughShell
import Mathlib.Analysis.Normed.Module.Connected

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The complement of the sixteen points is connected. In the covering
Euclidean space the exceptional set is contained in the half lattice. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.FlatHodge
open Hopf FlatCone

def regularPart : Set Torus := (range halfPeriod)ᶜ

theorem regular_open : IsOpen regularPart := (finite_range halfPeriod).isClosed.isOpen_compl

theorem countable_lifts : (wrap ⁻¹' range halfPeriod).Countable := by
  let c : (Fin 4 → ℤ) → Source := fun n i => (n i:ℝ)/2
  refine ((countable_range c).image toBasis.symm).mono ?_
  rintro x ⟨b,hb⟩
  have e : wrap (x+x)=0 := by
    rw [wrap_add,← hb]
    exact (congrArg (fun z => z + halfPeriod b) (neg_halfPeriod b).symm).trans
      (neg_add_cancel _)
  rw [wrap,map_add] at e
  have g (i : Fin 4) : ∃ n : ℤ, n • (1:ℝ)=toBasis x i+toBasis x i :=
    (AddCircle.coe_eq_zero_iff _).mp (congrFun e i)
  choose n hn using g
  refine ⟨toBasis x,⟨n,?_⟩,toBasis.symm_apply_apply x⟩
  funext i
  have t := hn i
  rw [zsmul_eq_mul,mul_one] at t
  unfold c
  linarith

theorem regular_connected : IsConnected regularPart := by
  have rank : 1 < Module.rank ℝ Source := by
    rw [← Module.finrank_eq_rank]
    norm_num [Source,Module.finrank_pi]
  have c := countable_lifts.isConnected_compl_of_one_lt_rank rank
  have s := wrap_surjective
  have eqn : wrap '' (wrap ⁻¹' range halfPeriod)ᶜ = regularPart :=
    Set.image_preimage_eq regularPart s
  rw [← eqn]
  exact c.image wrap continuous_wrap.continuousOn

theorem small_mass {P : Source → Prop} (a : ∀ᶠ x in 𝓝 (0:Source), P x) :
    ∃ b : ℝ, 0<b ∧ ∀ x, mass x≤b → P x := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp a
  refine ⟨(r/2)^2,by positivity,?_⟩
  intro x hx
  apply h
  rw [mem_ball_zero_iff]
  apply (norm_le_sqrt_mass x).trans_lt
  exact (Real.sqrt_lt' hr).mpr (hx.trans_lt (by nlinarith))

theorem off_at_tip (b : Tip) : ∀ᶠ x in 𝓝 (0:Source),
    x≠0 → halfPeriod b+wrap x ∈ regularPart := by
  let S := range halfPeriod \ {halfPeriod b}
  have a : Sᶜ ∈ 𝓝 (halfPeriod b+wrap 0) :=
    ((finite_range halfPeriod).diff).isClosed.isOpen_compl.mem_nhds (by simp [S])
  have c : Continuous (fun x => halfPeriod b+wrap x) := continuous_const.add continuous_wrap
  filter_upwards [c.continuousAt.preimage_mem_nhds a,
    closedBall_mem_nhds (0:Source) coreRadius_pos] with x hx h
  intro hn u
  have z : halfPeriod b+wrap x=halfPeriod b := by
    by_contra ne
    exact hx ⟨u,ne⟩
  have x0 : wrap x=0 := add_left_cancel (z.trans (add_zero _).symm)
  apply hn
  rw [← centered_wrap_quarter (mem_closedBall_zero_iff.mp h),x0,← wrap_zero,
    centered_wrap_quarter (by simpa using coreRadius_pos.le)]

end Ricci5.Kummer.FlatHodge
