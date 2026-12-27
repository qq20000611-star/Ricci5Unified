import Ricci5.KummerA2Continuity

/-! # Ordered spatial jets and one-sided time derivatives on a closed interval -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def Temporal (J : Set ℝ) (F G : Field) :=
  ∀ x : E, ∀ t ∈ J, HasDerivWithinAt (fun s => F (s,x)) (G (t,x)) J t

structure Jets (J : Set ℝ) (V : Tower) (k : ℕ) : Prop where
  space : ∀ w, degree w + 1 ≤ k → ∀ i, ∀ t ∈ J, Spatial i (V w) (V (some i::w)) t
  time : ∀ w, degree w + 2 ≤ k → Temporal J (V w) (V (none::w))

variable {I J : Set ℝ} {F G A H : Field} {V W : Tower} {i : Ix} {t : ℝ} {k l : ℕ}

theorem Along.temporalOn (h : Along none F G) (J : Set ℝ) : Temporal J F G :=
  fun x t _ => (h.temporal x t).hasDerivWithinAt

theorem Spatial.add (h : Spatial i F G t) (j : Spatial i A H t) :
    Spatial i (F+A) (G+H) t := fun x => (h x).add (j x)
theorem Spatial.sub (h : Spatial i F G t) (j : Spatial i A H t) :
    Spatial i (F-A) (G-H) t := fun x => (h x).sub (j x)

theorem Temporal.add (h : Temporal J F G) (j : Temporal J A H) :
    Temporal J (F+A) (G+H) := fun x r a => (h x r a).add (j x r a)
theorem Temporal.sub (h : Temporal J F G) (j : Temporal J A H) :
    Temporal J (F-A) (G-H) := fun x r a => (h x r a).sub (j x r a)

theorem Jets.add (h : Jets J V k) (j : Jets J W k) : Jets J (V+W) k :=
  ⟨fun w p a s v => (h.space w p a s v).add (j.space w p a s v),
    fun w p => (h.time w p).add (j.time w p)⟩
theorem Jets.sub (h : Jets J V k) (j : Jets J W k) : Jets J (V-W) k :=
  ⟨fun w p a s v => (h.space w p a s v).sub (j.space w p a s v),
    fun w p => (h.time w p).sub (j.time w p)⟩

theorem Jets.restrict (h : Jets J V k) (e : I ⊆ J) (b : l ≤ k) : Jets I V l :=
  ⟨fun w p a s v => h.space w (p.trans b) a s (e v),
    fun w p x t j => (h.time w (p.trans b) x t (e j)).mono e⟩

theorem Jets.shift (h : Jets J V k) (u : Word) (e : degree u ≤ k) :
    Jets J (fun w => V (w++u)) (k-degree u) := by
  refine ⟨fun w p => h.space (w++u) ?_,fun w p => h.time (w++u) ?_⟩ <;>
    rw [degree_append] <;> omega

structure ClassicalOn (J : Set ℝ) (D : Set Y) (V : Tower) (k : ℕ) (a M : ℝ) : Prop where
  jets : Jets J V k
  estimates : Whole D V k a M

abbrev Par (T : ℝ) (V : Tower) (k : ℕ) (a M : ℝ) :=
  ClassicalOn (Icc 0 T) (slab T) V k a M

end Ricci5.Kummer.AxisHeat
