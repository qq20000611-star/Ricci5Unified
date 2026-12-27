import Ricci5.KummerMainReadings

/-! # A compact invariant set with both local window bounds and periodic estimates -/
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

open Drift

def sector (s : Setup) (M : ℝ) : Set Triple := {E | ∀ i,
  Readings s.slab s.pattern s.slab.k (E i) M ∧ ∀ j, outside s.slab (E i j)}

variable {M N : ℝ} {E : Triple}

theorem sector_closed (s : Setup) (M : ℝ) : IsClosed (s.sector M) := by
  apply isClosed_of_closure_subset
  intro E h i
  have : (𝓝[s.sector M] E).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h
  have t : Tendsto (fun V : Triple => V i) (𝓝[s.sector M] E) (𝓝 (E i)) :=
    ((continuous_apply i).tendsto _).mono_left nhdsWithin_le_nhds
  have k : ∀ᶠ V in 𝓝[s.sector M] E, V ∈ s.sector M := eventually_mem_nhdsWithin
  refine ⟨Readings.limit t (k.mono fun _ v => (v i).1),fun j x y => ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq (Limits.point t j x) tendsto_const_nhds
    (k.mono fun _ v => (v i).2 j x y)

theorem sector_convex (s : Setup) (M : ℝ) : Convex ℝ (s.sector M) := by
  intro U f V g a b d e j i
  have m : |a| * M + |b| * M = M := by
    rw [abs_of_nonneg d,abs_of_nonneg e,←add_mul,j,one_mul]
  refine ⟨((((f i).1.mul a).add ((g i).1.mul b))).mono m.le,fun k v x => ?_⟩
  simp [(f i).2 k v x,(g i).2 k v x]

theorem sector_compact (s : Setup) (M : ℝ) : IsCompact (s.sector M) := by
  refine (isCompact_univ_pi (fun _ : Fin 3 => compact_cube M)).of_isClosed_subset
    (s.sector_closed M) ?_
  intro V k i _ j _ v _
  apply abs_le.mp
  by_cases e : v ∈ s.slab.strip
  · exact (k i).1.global.sup _ _ e
  rw [(k i).2 j _ e,abs_zero]
  exact (k i).1.nn

theorem sector_zero (s : Setup) (m : 0 ≤ M) : (0 : Triple) ∈ s.sector M :=
  fun _ => ⟨(Drift.Readings.zero _ _ _).mono m,fun _ _ _ => rfl⟩

theorem sector_mono (s : Setup) (m : M ≤ N) : s.sector M ⊆ s.sector N :=
  fun _ h i => ⟨(h i).1.mono m,(h i).2⟩

def width (s : Setup) := (s.d.floor / 16) / s.loss^s.p.k
theorem width_pos (s : Setup) : 0 < s.width := by
  have := s.d.floor_pos
  have := zero_lt_one.trans_le s.loss_ge
  unfold width
  positivity

theorem sector_ball (s : Setup) (l : ℝ) :
    s.sector (s.width*l^2) ⊆ s.ball l := by
  intro E e i
  obtain ⟨m,o⟩ := e i
  have k := one_le_pow₀ s.loss_ge (n:=s.p.k)
  have g : s.loss^s.p.k * (s.width*l^2) = s.budget l := by
    rw [width,←mul_assoc,mul_div_cancel₀ _ (zero_lt_one.trans_le k).ne']
    rfl
  have w := (le_mul_of_one_le_left m.nn k).trans_eq g
  refine ⟨fun _ h j => o j _ h,m.deriv,m.circ,m.sym (by simp [pattern]),
    Full.mono m.global zero_lt_one w,fun x h => ?_⟩
  exact (convert_boxes m.nn m.deriv m.circ m.global m.near h).mono (pos h) g.le

end Setup

end Ricci5.Kummer.Main
