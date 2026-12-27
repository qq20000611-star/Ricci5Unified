import Ricci5.KummerA2PolarBounds

/-! # Character projection of a weighted forcing, including the axis -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {F H : Field} {G : Ix → Field} {D D' : Set Y}
  {T α θ p M N s : ℝ} {c : Parity} {L : Cover}

variable {b : Collar}

theorem Tail.polarize (h : Tail L.radius b T α θ M F) (c : Parity) :
    Tail L.radius b T α θ M (polar c.val F) := by
  have j : MapsTo inversion.apply (slab T) (slab T) :=
    fun _ hx => (inversion.slab_eq T _).mpr hx
  have eq (z : Y) : L.radius.ρ (inversion.apply z).2 = L.radius.ρ z.2 := by
    rw [invert_apply,L.even]
  have localMap (z : Y) (q : ℝ) :
      MapsTo inversion.apply (box T z q) (box T (inversion.apply z) q) :=
    fun _ hx => ⟨j hx.1,hx.2.invert⟩
  have far : MapsTo inversion.apply (exterior L.radius b T) (exterior L.radius b T) :=
    fun y hy => ⟨j hy.1,(show b.δ₀/2 ≤ L.radius.ρ y.2 from hy.2).trans_eq (eq y).symm⟩
  refine ⟨h.exp,h.nn,?_,?_,?_,h.farSup.polarize h.farSup far c.abs,
    h.farOsc.polarize h.farOsc far c.abs⟩
  · intro z hz he
    rw [polar,h.zero z hz he,h.zero _ (j hz) ((eq z).trans he)]
    ring
  · intro z hz p q
    have g := h.localSup _ (j hz) (p.trans_eq (eq z).symm) ((eq z).trans_le q)
    rw [eq] at g
    exact (h.localSup z hz p q).polarize g (localMap _ _) c.abs
  · intro z hz p q
    have g := h.localOsc _ (j hz) (p.trans_eq (eq z).symm) ((eq z).trans_le q)
    rw [eq] at g
    exact (h.localOsc z hz p q).polarize g (localMap _ _) c.abs

theorem Tail.add {r : Radius} (h : Tail r b T α θ M F) (k : Tail r b T α θ N H) :
    Tail r b T α θ (M+N) (F+H) := by
  refine ⟨h.exp,add_nonneg h.nn k.nn,?_,?_,?_,h.farSup.add k.farSup,h.farOsc.add k.farOsc⟩
  · intro z hz p
    rw [Pi.add_apply,h.zero _ hz p,k.zero _ hz p,add_zero]
  · intro z hz p q
    rw [add_mul]
    exact (h.localSup z hz p q).add (k.localSup z hz p q)
  intro z hz p q
  rw [add_mul]
  exact (h.localOsc z hz p q).add (k.localOsc z hz p q)

end Ricci5.Kummer.AxisHeat
