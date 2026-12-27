import Ricci5.KummerA2LiftedHeat
import Ricci5.KummerA2Tangential

/-! # A Whitney reconstruction of the actual axis jets of the rough solution -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

structure Reproduces (L : Cover) (T B θ A : ℝ) (c : Parity)
    (H : Field) (U W : Tower) : Prop where
  regular : ClassicalOn univ univ W 3 θ A
  component : Component L c W
  past : ∀ z : Y, z.1 ≤ 0 → ∀ w, W w z = 0
  jet : ∀ z ∈ L.radius.axis, z ∈ slab T → Represents T U W z
  series : ∀ z ∈ L.radius.axis, ∀ w, degree w ≤ 3 →
    HasSum (fun n => piece (scale B n) (extend T H) w z) (W w z)
  trace : ∀ w, Normal w → w.length ≤ 3 → ∀ v ∈ L.marks,
    OnLine v (fun u => W (u++w)) (3-w.length) θ A
  vanish : ∀ w, Normal w → c.val * (-1:ℝ)^w.length ≠ 1 →
    ∀ z ∈ L.radius.axis, W w z = 0
  operator : ∀ z ∈ L.radius.axis, z.1 ≤ T → P W z = 0 ∧ ∀ i, gradientP W i z = 0

variable {L : Cover} {s : Collar} {T B a θ M C : ℝ} {c : Parity} {H : Field}

theorem Tail.reproduces (f : Tail L.radius s T a θ M H) (h : Lift L T c H)
    (d : 0 < B) (k : T ≤ B^2) (j : Prices L.radius s B a θ C) :
    Reproduces L T B θ (C*M) c H (roughJet B (extend T H))
      (whitney L.radius B (extend T H)) := by
  let W := whitney L.radius B (extend T H)
  have r := f.weighted
  have u := r.rebuild d
  have l := h.reconstruction d f.rough.data
  have q : ClassicalOn univ univ W 3 θ (C*M) :=
    ⟨u.jets,whole_mono u.estimates (j.extension f.exp f.nn)⟩
  refine ⟨q,l,fun _ t => whitney_past _ f.rough.past d t,
    fun _ p t => r.represents d k p t,fun _ p => r.trace_sum d p,?_,
    fun _ n v _ x => l.vanishing n v x,?_⟩
  · intro w n e v _
    rw [←n.degree_eq] at e ⊢
    exact (q.suffix w e).line v
  · intro z x t
    exact ⟨r.op_zero d (t.trans k) x,r.grad_zero d (t.trans k) x⟩

end Ricci5.Kummer.AxisHeat
