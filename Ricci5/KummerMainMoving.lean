import Ricci5.KummerMainApertures
import Ricci5.KummerA3Scales

/-! # Moving-cap scales induced by the fixed finite Fourier seed -/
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

open MovingCap

/-- The indices may cut off time in an arbitrary way. The reference is
independent of the unknown phase, regular field and inner correction. -/
def moving (s : Setup) {D : ℕ → Type*} (f : ∀ n, D n → s.domain)
    {l : ℕ → ℝ} (j : ∀ n, s.Small (l n)) (t : Tendsto l atTop (𝓝 0))
    {g : ℕ → ℝ} (nn : ∀ n, 0 ≤ g n) (zero : Tendsto g atTop (𝓝 0)) :
    Scales D where
  a n x := s.ref (l n) (f n x)
  I n x := s.I (l n) (f n x)
  R n x := s.outer (l n) (f n x)
  L n x := s.L (f n x)
  p := 8/5
  σ := 2/5
  range := by constructor <;> norm_num
  pos n x := ref_pos (f n x).2 (j n).pos
  inner n x := (j n).inner (f n x).2
  collar n x := (j n).buffer (f n x).2
  length n x := (j n).long (f n x).2
  ρ n := s.price (42/100) 0 (l n)
  slow n := s.price (42/100) 1 (l n)
  separated n := s.price (57/100) 0 (l n)
  geo := g
  outer n x := unweighted (f n x).2 (j n).pos (by norm_num)
  short n x := (j n).slow (f n x).2
  thin n x := (j n).core (f n x).2
  nonneg := nn
  shrinks := (s.price_zero (by norm_num) _).comp
    (tendsto_nhdsWithin_iff.mpr ⟨t,Eventually.of_forall fun n => (j n).pos⟩)
  freezes := (s.price_zero (by norm_num) _).comp
    (tendsto_nhdsWithin_iff.mpr ⟨t,Eventually.of_forall fun n => (j n).pos⟩)
  separates := (s.price_zero (by norm_num) _).comp
    (tendsto_nhdsWithin_iff.mpr ⟨t,Eventually.of_forall fun n => (j n).pos⟩)
  defect := zero

theorem moving_limit (s : Setup) {D : ℕ → Type*} [∀ n, Nonempty (D n)]
    (f : ∀ n, D n → s.domain)
    {l : ℕ → ℝ} (j : ∀ n, s.Small (l n)) (t : Tendsto l atTop (𝓝 0))
    {g : ℕ → ℝ} (nn : ∀ n, 0 ≤ g n) (zero : Tendsto g atTop (𝓝 0)) :
    Tendsto (s.moving f j t nn zero).ε atTop (𝓝 0) :=
  (s.moving f j t nn zero).small

theorem sequence (s : Setup) :
    ∃ l : ℕ → ℝ, (∀ n, s.Small (l n)) ∧ Tendsto l atTop (𝓝 0) := by
  obtain ⟨u,hu⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  obtain ⟨n,h⟩ := eventually_atTop.1 (hu.eventually s.eventually_small)
  exact ⟨fun k => u (k+n),fun k => h _ (Nat.le_add_left _ _),
    (hu.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat n)⟩

end Setup

end Ricci5.Kummer.Main
