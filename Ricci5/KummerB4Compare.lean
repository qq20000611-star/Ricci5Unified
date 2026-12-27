import Ricci5.KummerB4Correction
import Ricci5.KummerB4Transfer
import Ricci5.KummerB4Frozen
import Ricci5.KummerB4Parabolic

/-! # Comparison with the physical blockwise heat operator -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
variable {I : Type*} {d : Grid I} {w u : I → ℝ}

namespace Base
variable {P Q : Points I → Base X} {v z : Points I → ChangeField X}
    {r s : Points I → Sharp (Space X)} {t t' : Points I → Form (Space X)}
variable (a : Frame X ι) (x y : Space X)
theorem correction_bound {σ : I → ℝ}
    {g : Points I → Jet X} {b : Points I → Sharp X} {k : Points I → ℝ}
    (e : Nearby d σ P (fun i => frozen (g i) (b i) (k i)))
    (j : Accept P (fun i => v i+z i) r d) (l : Accept P v s d)
    (h : H d w v) (m : H d u z) {C : ℝ} (c : ∀ i, (w+u) i ≤ C) :
    H d ((w+u)*u+u*σ) (fun i =>
      value a.axial x y (P i) (t i) (v i+z i) (r i) - value a.axial x y (P i) (t i) (v i) (s i) -
        interior a (g i) (b i) (k i) (z i).1 (z i).2 x y) := by
  have q := insert_w a.axial x y j l (t:=t) h m c
  refine (q.add' (action_diff a.axial x y e m)).congr fun i => ?_
  rw [frozen_action,sub_add_sub_cancel]

end Base

end Ricci5.Kummer.Residual
