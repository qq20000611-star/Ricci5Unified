import Ricci5.KummerB4RemoveScale
import Ricci5.KummerB4Dilate

/-! # Only two powers of the tube radius are lost on the flat two-jet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {I : Type*} {d : Grid I} {w u : I → ℝ}

variable {h : Points I → Jet V} {s : I → ℝ}

theorem H.scaled_jet (p : Small s) (hs : ∀ i, 0 < s i)
    (z : H d (s^2*w) (fun i => (h i).dilate (s i.1))) : H d w h := by
  have a := H.remove_scale (u:=s^2) (f:=fun i => (h i).dd) (w:=w) z.snd.snd
    (fun i => sq_pos_of_pos (hs i))
  have b := H.remove_scale (u:=s) (w:=s*w) (f:=fun i => (h i).d)
    (by rw [←mul_assoc,←sq]; exact z.snd.fst) hs
  have w₀ := a.nonneg
  exact (z.fst.mono (u:=w) (fun i =>
    mul_le_of_le_one_left (w₀ _) (p.square.le i))).pair
    ((b.mono (fun i => mul_le_of_le_one_left (w₀ _) (p.le i))).pair a)

omit [FiniteDimensional ℝ V] in
theorem Jet.dilate_sub (g k : Jet V) (s : ℝ) :
    (g-k).dilate s = g.dilate s - k.dilate s := by
  exact (sub_eq_iff_eq_add.mpr (by rw [←Jet.dilate_add,sub_add_cancel])).symm

end Ricci5.Kummer.Residual
