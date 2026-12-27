import Ricci5.KummerMainNormalize
import Ricci5.KummerMainPhysical
import Ricci5.KummerMainPower
import Ricci5.CoreWeights

/-! # Both central fibres in physical time and the scales entering the Gauss estimate -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

namespace Clock
variable {D : ℝ → ℝ} {x y t z : ℝ}

variable {E : Triple}

def sample (d : s.Clock D) (z t : ℝ) : Point := (d.τ t,z)

theorem sample_mem (d : s.Clock D) (z : ℝ) (i : t ∈ Ico 0 d.stop) :
    d.sample z t ∈ s.domain := d.inside i

theorem near (d : s.Clock D) (z : ℝ) :
    ∀ᶠ t in 𝓝[<] d.stop, d.sample z t ∈ s.domain :=
  (show ∀ᶠ t in 𝓝[<] d.stop, t ∈ Ico 0 d.stop from Ico_mem_nhdsLT d.positive_stop).mono
    fun _ j => d.sample_mem z j

theorem vanishes (d : s.Clock D) (e : s.pattern.atEvent z) :
    Tendsto (fun t => s.ρ (d.sample z t)) (𝓝[<] d.stop) (𝓝 0) := by
  have q0 : q s.z z = 0 := by
    rcases e with rfl|rfl <;> simp [q,pattern,Pattern.center]
  have a : Tendsto d.τ (𝓝[<] d.stop) (𝓝 s.p.T) := d.event.mono_right nhdsWithin_le_nhds
  simpa [sample,ρ,σ,q0] using ((tendsto_const_nhds (x:=s.p.T)).sub a).sqrt

def radius (d : s.Clock D) (l : ℝ) (E : Triple) (z t : ℝ) := s.actual l E (d.sample z t)
def size (d : s.Clock D) (l : ℝ) (z t : ℝ) := s.ref l (d.sample z t)
def length (d : s.Clock D) (z t : ℝ) := s.L (d.sample z t)

def scales (d : s.Clock D) (a : 0 < l) (b : E ∈ s.ball l) (e : s.pattern.atEvent z) :
    AxialScales (𝓝[<] d.stop) (d.radius l E z) where
  weight t := s.ρ (d.sample z t)
  slow := d.length z
  order := s.p.m
  radiusConstant := 2*(s.U*l)
  slowConstant := s.r
  order_ge := le_trans (by decide : 3 ≤ 1000) s.pars.large
  radiusConstant_pos := mul_pos (by norm_num) (mul_pos s.U_pos a)
  slowConstant_pos := s.ap.pos
  scale_pos := (d.near z).mono fun _ h => actual_pos h a b
  weight_pos := (d.near z).mono fun _ h => Setup.pos h
  weight_zero := d.vanishes e
  radius_bound := by
    filter_upwards [d.near z] with t h
    rw [mul_assoc]
    exact (comparable h a b).2.trans (mul_le_mul_of_nonneg_left (reference_upper h a.le)
      (by norm_num))
  slow_bound := (d.near z).mono fun _ h => (length_eq h).ge

theorem shrinks (d : s.Clock D) (a : 0 < l) (b : E ∈ s.ball l) (e : s.pattern.atEvent z) :
    Tendsto (d.radius l E z) (𝓝[<] d.stop) (𝓝 0) := (s.collapse a b e).comp d.event

def radii (d : s.Clock D) (a : 0 < l) (b : E ∈ s.ball l) (z : ℝ) :
    CoreRadii (𝓝[<] d.stop) (d.radius l E z) where
  reference := d.size l z
  chartRadius t := 2*d.radius l E z t
  comparison := 2
  comparison_pos := by norm_num
  reference_pos := (d.near z).mono fun _ h => ref_pos h a
  chart_pos := (d.near z).mono fun _ h => mul_pos (by norm_num) (actual_pos h a b)
  reference_le := by
    filter_upwards [d.near z] with t h
    unfold size radius
    linarith only [(comparable h a b).1]
  scale_le := by
    filter_upwards [d.near z] with t h
    unfold radius
    linarith only [actual_pos h a b]
  chart_le := Eventually.of_forall fun _ => le_rfl

end Clock

end Setup

end Ricci5.Kummer.Main
