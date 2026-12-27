import Ricci5.KummerB4Updated
import Ricci5.KummerB4Response

/-! # A uniform smallness threshold for both the original and inserted metric -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

namespace Box
variable {o : Box I X} {p : I → Scale}
variable {C : I → ℝ}

def refresh (o : Box I X) : Box I X :=
  { o with
    r₀ := Base.updated o.z.actual o.v
    r := Base.updated o.z.actual (fun i => o.v i+o.cut i)
    rF := Base.updated o.z.regular o.v }

structure Symmetric (o : Box I X) : Prop where
  lift : ∀ i, (o.v i).1.Sym
  cut : ∀ i x y, (o.κ i).2.2.1 x y = (o.κ i).2.2.1 y x
  field : ∀ i, (o.w i).1.Sym

namespace Data
variable (h : o.Data d p C)
include h
theorem refreshed : o.refresh.Data d p C :=
  ⟨h.tube,h.ratio,h.geometry,h.orthogonal,h.lapse,h.exact,h.elliptic,h.taper,h.compare,
    h.kt,h.dq,h.regular,h.cutoff,h.correction⟩

theorem sound_of_norm (q : o.Symmetric) {c : ℝ} (t : 0 < c)
    (g : ∀ i, Elliptic c (o.z.actual i).metric.val)
    (g₀ : ∀ i, Elliptic c (o.z.regular i).metric.val)
    (v : ∀ i, ‖(o.v i).1.val‖ ≤ c/2)
    (u : ∀ i, ‖(o.v i+o.cut i).1.val‖ ≤ c/2) :
    o.refresh.Sound d ∧ Base.Accept o.z.regular o.v o.refresh.rF d := by
  have j (i) := (p i).reg_le.trans (show (1:ℝ) ≤ 2 by norm_num)
  have j' (i) : (p i).reg+(p i).omega ≤ 2 := by linarith [(p i).reg_le,(p i).omega_le]
  have l (i) : (o.v i+o.cut i).1.Sym :=
    (q.lift i).add ((o.κ i).sym (o.w i) (q.cut i) (q.field i))
  exact ⟨⟨Base.accept_of_norm h.geometry.close.left h.geometry.valid t g h.regular j q.lift v,
    Base.accept_of_norm h.geometry.close.left h.geometry.valid t g h.total j' l u⟩,
    Base.accept_of_norm h.geometry.close.right h.geometry.validFlat t g₀ h.regular j q.lift v⟩

def threshold (c : ℝ) := c/2 / (h.regular.fst.fst.cost + h.total.fst.fst.cost)

theorem threshold_pos {c : ℝ} (t : 0 < c) : 0 < h.threshold c :=
  div_pos (half_pos t) (add_pos h.regular.fst.fst.pos h.total.fst.fst.pos)

theorem sound (q : o.Symmetric) {c : ℝ} (t : 0 < c)
    (g : ∀ i, Elliptic c (o.z.actual i).metric.val)
    (g₀ : ∀ i, Elliptic c (o.z.regular i).metric.val)
    (e : ∀ i, (p i).ε + (p i).gain ≤ h.threshold c) :
    o.refresh.Sound d ∧ Base.Accept o.z.regular o.v o.refresh.rF d := by
  have a := h.regular.fst.fst
  have b := h.total.fst.fst
  have r (i) : (p i).reg ≤ (p i).ε := (p i).reg_le_gauge.trans
    (mul_le_of_le_one_right (p i).nn (p i).unit)
  have u (i) := (le_div_iff₀ (add_pos a.pos b.pos)).mp (e i)
  apply h.sound_of_norm q t g g₀
  · intro i
    refine (a.val i).trans ?_
    rw [mul_comm]
    exact (mul_le_mul ((r _).trans (le_add_of_nonneg_right (p i.1).gain_pos.le))
      (le_add_of_nonneg_right b.pos.le) a.pos.le
      (add_nonneg (p i.1).nn (p i.1).gain_pos.le)).trans (u i.1)
  · intro i
    refine (b.val i).trans ?_
    rw [mul_comm]
    exact (mul_le_mul (add_le_add (r i.1) (p i.1).size)
      (le_add_of_nonneg_left a.pos.le) b.pos.le
      (add_nonneg (p i.1).nn (p i.1).gain_pos.le)).trans (u i.1)
end Data

end Box

end Ricci5.Kummer.Residual
