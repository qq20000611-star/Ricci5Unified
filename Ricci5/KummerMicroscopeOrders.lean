import Ricci5.KummerEchoMeasures

/-! # Natural powers for the three differentiated period slots -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Microscope

open Kummer Kummer.AxisHeat Kummer.Main Kummer.Terminal Terminal.Mirror
open Panel
open AxialFamily (stamp at_angle stamp_on)
open Outside (duration duration_pos)
open Kummer.PeriodFrame (magnitude)
open ALE (Spin)
open AtlasHeat
variable [FlatShape] {L : Setup} {i : Stage L} {r R s t u v c h : ℝ}
  {x : E} {z y : Y} {p : Ultrafilter ℕ}

variable {N : ℕ} {j : Fin 3} {s₀ : Slot}
def HasOrder (s₀ : Slot) (N : ℕ) : Prop := (s₀ = .z ∧ N = 1) ∨
  ((s₀ = .t ∨ s₀ = .zz) ∧ N = 2)
namespace HasOrder

variable (e : HasOrder s₀ N)
include e

omit [FlatShape] in
theorem degree : 1 ≤ N ∧ N ≤ 2 := by rcases e with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega

theorem estimate (a : Focus i) (j : Fin 3) :
    Source (cyl L.slab a.pin (2*a.extent)) (L.field i.l i.H j s₀) L.p.α
      (0-(N:ℝ)) a.extent (32*a.mass^2) := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl|rfl,rfl⟩
  · simpa only [Nat.cast_one,←mul_assoc,show (2:ℝ)*16=32 by norm_num] using!
      (a.full j).first (p:=L.slab) a.long (by positivity) (rect_cyl _ _ _)
        (Setup.field_regular i.phase j).1
  · rw [Nat.cast_ofNat]
    exact ((a.full j).time (p:=L.slab)).mono (N:=32*a.mass^2) a.long (by nlinarith [sq_nonneg a.mass])
  · rw [Nat.cast_ofNat]
    exact ((a.full j).second (p:=L.slab)).mono (N:=32*a.mass^2) a.long (by nlinarith [sq_nonneg a.mass])

omit [FlatShape] in
theorem power (v : 0 < s) (u : 0 < r) (w : r/2 ≤ s) :
    r^N ≤ 4*s^N := by
  rcases e with ⟨_,rfl⟩|⟨_,rfl⟩
  · simpa only [pow_one] using (show r ≤ 4*s by linarith)
  nlinarith [pow_le_pow_left₀ u.le (show r ≤ 2*s by linarith) 2]

end HasOrder

end Ricci5.Microscope
