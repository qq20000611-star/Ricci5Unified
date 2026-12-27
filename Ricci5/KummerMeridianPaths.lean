import Ricci5.KummerMeridianReference
import Ricci5.TimeStripCutoff
import Ricci5.KummerFoliationProjection

/-! # A global admissible period path with the prescribed two-jet -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Meridian

open Kummer Kummer.Residual Kummer.PeriodFrame
open ALE (Spin)
open EguchiHanson
open Pencil
variable {u : Stroke} {b t : ℝ} {x y z : Space4} {ξ : Spin}
    {ι : Type*} [Fintype ι] {i j : Fin 4} {A T : ℝ → Spin}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}

theorem extend (h : Mark.Band u.value) :
    ∃ A : ℝ → Spin, (∀ s, ALE.regular (A s)) ∧ ContDiff ℝ 2 A ∧ A =ᶠ[𝓝 0] u.curve := by
  have d : ContDiff ℝ 2 u.curve := by unfold Stroke.curve; fun_prop
  have k : ∀ᶠ s in 𝓝 (0:ℝ), Mark.Band (u.curve s) :=
    (show Tendsto u.curve (𝓝 0) (𝓝 u.value) by simpa using d.continuous.tendsto 0).eventually h.nearby
  obtain ⟨a,b,⟨l,r⟩,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp k
  obtain ⟨f,w,v,g⟩ := Analysis.smooth_local_time (show (0:ℝ) ∈ Ioo a b from ⟨l,r⟩)
  exact ⟨u.curve ∘ f,fun s => (e (v s)).1,d.comp (w.of_le (by simp)),
    g.mono fun t i => by simp [i]⟩

theorem spin_rate (k : ALE.regular (A t)) (d : DifferentiableAt ℝ A t) :
    ALE.spin A t = Mark.spin (A t) (deriv A t) := by
  have l := ((lift_smoothAt k).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t d.hasDerivAt
  rw [ALE.spin,ALE.angular,ALE.attitude,l.deriv]
  rfl

theorem germ (k : ∀ s, ALE.regular (A s)) (d : ContDiff ℝ 2 A) (e : A =ᶠ[𝓝 0] u.curve) :
    ALE.spin A =ᶠ[𝓝 0] spin u := by
  filter_upwards [e,e.eventuallyEq_nhds] with s y z
  rw [spin_rate (k s) (d.differentiable (by norm_num) s),y,z.deriv_eq,(u.curve_rate s).deriv]
  rfl

end Ricci5.Meridian
