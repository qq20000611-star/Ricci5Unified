import Ricci5.KummerA2PolarTail
import Ricci5.KummerA2PolarRegular
import Ricci5.KummerA2Application

/-! # The source sum space with symmetry required only of the total -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {F H : Field} {G : Ix → Field} {D D' : Set Y}
  {T α θ p M N s : ℝ} {c : Parity} {L : Cover}

variable {b : Collar} {Z : Field}

/-- For periodic data, a single periodic regular summand suffices.
    The two components need not be chosen with the final symmetry. -/
def SumSpace (L : Cover) (b : Collar) (T α θ N M : ℝ) (Z : Field) : Prop :=
  ∃ F H : Field, ∃ G : Ix → Field, Regular T α N F G ∧ Tail L.radius b T α θ M H ∧
    Periodic L T F ∧ EqOn (F+H) Z (slab T)

theorem SumSpace.characters (h : SumSpace L b T α θ N M Z)
    (a : L.Stable) (p : Lift L T c Z) :
    ∃ F H : Field, ∃ G : Ix → Field, Regular T α N F G ∧ Tail L.radius b T α θ M H ∧
      Lift L T c F ∧ Lift L T c H ∧ EqOn (F+H) Z (slab T) := by
  obtain ⟨F,H,G,regular,tail,per,eq⟩ := h
  have k : Periodic L T H := by
    intro v hv z hz
    have e := eq (show (z.1,z.2+v) ∈ slab T from hz)
    rw [Pi.add_apply,per v hv z hz,p.period v hv z hz,←eq hz,Pi.add_apply] at e
    exact add_left_cancel e
  refine ⟨_,_,_,regular.polarize c,tail.polarize c,per.lift a c,k.lift a c,?_⟩
  rw [←polar_add]
  intro z hz
  refine Eq.trans ?_ (polar_eq p hz)
  rw [polar,polar,eq hz,eq ((inversion.slab_eq T z).mpr hz)]

theorem Regular.enlarge (r : Regular T α N F G) (h : N ≤ M) : Regular T α M F G :=
  ⟨r.frac,r.nn.trans h,r.spatial,r.sup.mono h,r.tick.mono h,
    fun i => (r.gradient i).mono h,fun i => (r.derivative i).mono h⟩

theorem Tail.enlarge {r : Radius} (f : Tail r b T α θ N H) (h : N ≤ M) :
    Tail r b T α θ M H := by
  refine ⟨f.exp,f.nn.trans h,f.zero,?_,?_,f.farSup.mono h,f.farOsc.mono h⟩
  · intro z hz p q
    exact (f.localSup _ hz p q).mono (mul_le_mul_of_nonneg_right h (by positivity))
  intro z hz p q
  exact (f.localOsc _ hz p q).mono (mul_le_mul_of_nonneg_right h (by positivity))

theorem SumSpace.enlarge {N' M' : ℝ} (h : SumSpace L b T α θ N M Z)
    (hn : N ≤ N') (hm : M ≤ M') : SumSpace L b T α θ N' M' Z := by
  obtain ⟨f,g,l,a,t,k,r⟩ := h
  exact ⟨_,_,_,a.enlarge hn,t.enlarge hm,k,r⟩

end Ricci5.Kummer.AxisHeat
