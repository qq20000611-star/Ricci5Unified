import Ricci5.KummerOutsideLinearity
import Ricci5.KummerFrozenComplete

/-! # Admissible parameters for a compact time-truncated problem -/
set_option maxHeartbeats 380000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Panel

open Kummer Kummer.AxisHeat Kummer.Main
open ProductAtlas AtlasHeat Parametrix
open AxialFamily Outside
variable [FlatShape] {s : Setup} {l t r T M : ℝ} {H : Setup.Triple}
  {U F : Tensor} {n : ℕ} {f : BaseMetric.Path}

structure Stage (s : Setup) where
  l : ℝ
  T : ℝ
  H : Setup.Triple
  small : 0 < l
  phase : H ∈ s.ball l
  cut : Cut s.slab T
  late : duration s * (3/4) ≤ T
  gate : Outside.Fits (Outside.width s l)
  strip : Frozen.Strip patch T s.p.α (family s T l H)
  aperture : ∀ t y, 256 * Mark.scale (family s T l H t y) < patch

theorem stages (s : Setup) :
    ∀ᶠ l in 𝓝[>] 0, ∀ T, Cut s.slab T → duration s * (3/4) ≤ T →
      ∀ H ∈ s.ball l, ∃ i : Stage s, i.l = l ∧ i.T = T ∧ i.H = H := by
  filter_upwards [self_mem_nhdsWithin,width_fits s,Frozen.admissible_strip s,opening_fits s]
    with l h q k m T d z H u
  exact ⟨⟨l,T,H,h,u,d,z,q,k T d H u,m T d H u⟩,rfl,rfl,rfl⟩

namespace Stage
variable (i : Stage s)

def path := family s i.T i.l i.H
def last := Real.sqrt (duration s - i.T)
def size := i.l + i.last
def pulse (n : ℕ) := control (Outside.width s i.l) s.z (duration s) n
def test (n : ℕ) := Outside.sample s.z (duration s) i.last n
theorem valid : Frozen.Strip patch i.T s.p.α i.path := i.strip

theorem bound : i.T < duration s :=
  lt_sub_iff_add_lt.mpr (by rw [add_comm]; exact i.cut.final)

theorem positive : 0 < i.last := Real.sqrt_pos.mpr (sub_pos.mpr i.bound)
theorem squared : i.last^2 = duration s - i.T := Real.sq_sqrt (sub_nonneg.mpr i.bound.le)

theorem measured : duration s - 2*i.last^2 ∈ Ioo 0 i.T := by
  rw [i.squared]
  constructor <;> linarith [i.late,i.bound,i.cut.pos]

end Stage

end Ricci5.Panel
