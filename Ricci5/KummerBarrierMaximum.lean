import Ricci5.FlatHeatMaximum

/-! # A closed manifold upper bound from the rate at spatial maxima -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Barrier

variable {X : Type*} [TopologicalSpace X] {T t C D A B K : ℝ} {f g r : ℝ → X → ℝ}

def Joint (T : ℝ) (f : ℝ → X → ℝ) :=
  ContinuousOn (Function.uncurry f) (Ico 0 T ×ˢ univ)

structure Rate (T : ℝ) (f : ℝ → X → ℝ) (C : ℝ) : Prop where
  continuous : Joint T f
  at_max : ∀ t ∈ Ioo 0 T, ∀ x, IsMaxOn (f t) univ x →
    ∃ d ≤ C, HasDerivAt (fun s => f s x) d t

theorem Joint.slice (h : Joint T f) (v : t ∈ Ico 0 T) : Continuous (f t) := by
  rw [←continuousOn_univ]
  exact h.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨v,mem_univ _⟩)

theorem Joint.plus (h : Joint T f) (k : Joint T g) (A : ℝ) :
    Joint T (fun t x => f t x + A*g t x) :=
  ContinuousOn.add h (ContinuousOn.mul continuousOn_const k)

theorem Joint.neg (h : Joint T f) : Joint T (fun t x => -f t x) :=
  ContinuousOn.neg h

variable [CompactSpace X]

theorem Rate.max_bound (h : Rate T f C) (b : ∀ x, f 0 x ≤ B)
    (k : t ∈ Ico 0 T) (x : X) : f t x ≤ B+(C+1)*t := by
  let v := fun u : ℝ × X => f u.1 u.2 - (C+1)*u.1
  have g : ContinuousOn v (Icc 0 t ×ˢ univ) :=
    (ContinuousOn.mono h.continuous (fun _ i => ⟨⟨i.1.1,i.1.2.trans_lt k.2⟩,i.2⟩)).sub
      (continuousOn_const.mul continuous_fst.continuousOn)
  obtain ⟨⟨s,y⟩,l,w⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨(t,x),⟨k.1,le_rfl⟩,mem_univ _⟩ g
  have z : s ∈ Icc 0 t := l.1
  rcases z.1.eq_or_lt with p|p
  · have j : v (t,x) ≤ v (s,y) := w ⟨⟨k.1,le_rfl⟩,mem_univ _⟩
    simp only [v,←p,mul_zero,sub_zero] at j
    exact sub_le_iff_le_add.mp (j.trans (b y))
  have u : IsMaxOn (f s) univ y := by
    intro a _
    have j : v (s,a) ≤ v (s,y) := w ⟨z,mem_univ _⟩
    exact (sub_le_sub_iff_right _).mp j
  obtain ⟨d,e,r⟩ := h.at_max _ ⟨p,z.2.trans_lt k.2⟩ y u
  have a : HasDerivAt (fun q => v (q,y)) (d-(C+1)) s := by
    have l := r.sub ((hasDerivAt_id' s).const_mul (C+1))
    rw [mul_one] at l
    exact l
  have o := Kummer.FlatHeat.past_derivative p a.differentiableAt
    (fun _ j => w (show (_,y) ∈ Icc 0 t ×ˢ (univ : Set X) from
      ⟨⟨j.1,j.2.trans z.2⟩,mem_univ _⟩))
  rw [a.deriv] at o
  linarith only [o,e]

end Ricci5.Barrier
