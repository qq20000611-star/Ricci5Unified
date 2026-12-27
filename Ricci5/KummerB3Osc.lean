import Ricci5.KummerB3Weights

/-!
# Simultaneous estimates for values and difference quotients

A comparison pair uses the weight at its first endpoint for *both*
values. In the application the endpoints carry the same central
cylinder and the same fibre point. The diagonal relation includes
the pointwise version with no additional regularity hypotheses.
-/
noncomputable section
open Set Real
namespace Ricci5.Kummer.Projection
variable {Ω : Type*}

structure Zone (Ω : Type*) where
  link : Ω → Ω → Prop
  d : Ω → Ω → ℝ
  refl : ∀ i, link i i
  nn : ∀ i j, link i j → 0 ≤ d i j

def Zone.diagonal (Ω : Type*) : Zone Ω := ⟨Eq,fun _ _ => 0,fun _ => rfl,fun _ _ _ => le_rfl⟩

structure Bounds (z : Zone Ω) (w f : Ω → ℝ) (K : ℝ) : Prop where
  pos : 1 ≤ K
  value : ∀ i, |f i| ≤ K*w i
  other : ∀ i j, z.link i j → |f j| ≤ K*w i
  osc : ∀ i j, z.link i j → |f i-f j| ≤ K*w i*z.d i j

def Big (z : Zone Ω) (w f : Ω → ℝ) := ∃ K, Bounds z w f K
variable {z : Zone Ω} {w v f g : Ω → ℝ} {K L : ℝ}

namespace Bounds
theorem nonneg (h : Bounds z w f K) : 0 ≤ K := zero_le_one.trans h.pos
theorem weight (h : Bounds z w f K) (i) : 0 ≤ w i :=
  nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (h.value i)) (zero_lt_one.trans_le h.pos)
theorem enlarge (h : Bounds z w f K) (k : K ≤ L) : Bounds z w f L where
  pos := h.pos.trans k
  value i := (h.value i).trans (mul_le_mul_of_nonneg_right k (h.weight i))
  other i j a := (h.other i j a).trans (mul_le_mul_of_nonneg_right k (h.weight i))
  osc i j a := (h.osc i j a).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right k (h.weight i)) (z.nn i j a))

theorem add (h : Bounds z w f K) (k : Bounds z w g L) :
    Bounds z w (fun i => f i+g i) (K+L) where
  pos := h.pos.trans (le_add_of_nonneg_right k.nonneg)
  value i := (abs_add_le _ _).trans ((add_le_add (h.value i) (k.value i)).trans_eq (add_mul ..).symm)
  other i j a := (abs_add_le _ _).trans
    ((add_le_add (h.other i j a) (k.other i j a)).trans_eq (add_mul ..).symm)
  osc i j a := by
    rw [add_sub_add_comm,add_mul,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.osc i j a) (k.osc i j a))

theorem mul (h : Bounds z w f K) (k : Bounds z v g L) :
    Bounds z (fun i => w i*v i) (fun i => f i*g i) (2*K*L) := by
  have p := one_le_mul_of_one_le_of_one_le h.pos k.pos
  have val (i j : Ω) (a : z.link i j) : |f j*g j| ≤ 2*K*L*(w i*v i) := by
    rw [abs_mul]
    have hw := h.weight i
    have hv := k.weight i
    have hk := h.nonneg
    apply (mul_le_mul (h.other _ _ a) (k.other _ _ a) (abs_nonneg _) (by positivity)).trans
    nlinarith only [mul_nonneg (zero_le_one.trans p) (mul_nonneg hw hv)]
  refine ⟨by linarith,fun i => val i i (z.refl i),val,?_⟩
  intro i j a
  have hw := h.weight i
  have hk := h.nonneg
  have hd := z.nn i j a
  rw [show f i*g i-f j*g j = (f i-f j)*g i + f j*(g i-g j) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add
    (mul_le_mul (h.osc i j a) (k.value i) (abs_nonneg _) (by positivity))
    (mul_le_mul (h.other i j a) (k.osc i j a) (abs_nonneg _) (by positivity))).trans_eq
      (by ring)

end Bounds

namespace Big

theorem weight (h : Big z w f) (i) : 0 ≤ w i := h.choose_spec.weight i
theorem congr (h : Big z w f) (a : ∀ i, f i = g i) : Big z w g := funext a ▸ h

theorem mono (h : Big z w f) (a : ∀ i, w i ≤ v i) : Big z v f := by
  obtain ⟨K,h⟩ := h
  have le (i : Ω) := mul_le_mul_of_nonneg_left (a i) h.nonneg
  exact ⟨K,h.pos,fun i => (h.value i).trans (le i),
    fun i j b => (h.other i j b).trans (le i),
    fun i j b => (h.osc i j b).trans (mul_le_mul_of_nonneg_right (le i) (z.nn _ _ b))⟩

theorem const (z : Zone Ω) (c : ℝ) : Big z 1 (fun _ => c) := by
  refine ⟨1+|c|,le_add_of_nonneg_right (abs_nonneg _),?_,?_,?_⟩
  · intro i; simp
  · intro i j _; simp
  · intro i j a; have := z.nn _ _ a; simp only [sub_self,abs_zero,Pi.one_apply]; positivity

theorem zero (z : Zone Ω) (hw : ∀ i, 0 ≤ w i) : Big z w (fun _ => 0) := by
  refine ⟨1,le_rfl,?_,?_,?_⟩
  · intro i; simp [hw]
  · intro i j _; simp [hw]
  · intro i j a; simp [mul_nonneg (hw _) (z.nn _ _ a)]

theorem neg (h : Big z w f) : Big z w (fun i => -f i) := by
  obtain ⟨K,h⟩ := h
  refine ⟨K,h.pos,fun i => ?_,fun i j a => ?_,fun i j a => ?_⟩
  · simpa using h.value i
  · simpa using h.other _ _ a
  · rw [neg_sub_neg,abs_sub_comm]; exact h.osc _ _ a

theorem add (h : Big z w f) (k : Big z w g) : Big z w (fun i => f i+g i) :=
  ⟨_,h.choose_spec.add k.choose_spec⟩

theorem sub (h : Big z w f) (k : Big z w g) : Big z w (fun i => f i-g i) := h.add k.neg

theorem mul (h : Big z w f) (k : Big z v g) :
    Big z (fun i => w i*v i) (fun i => f i*g i) :=
  ⟨_,h.choose_spec.mul k.choose_spec⟩

theorem left (h : Big z 1 f) (k : Big z v g) : Big z v (fun i => f i*g i) :=
  (h.mul k).mono (by simp)
theorem right (h : Big z w f) (k : Big z 1 g) : Big z w (fun i => f i*g i) :=
  (h.mul k).mono (by simp)
theorem const_mul (h : Big z w f) (a : ℝ) : Big z w (fun i => a*f i) := (const z a).left h
theorem mul_const (h : Big z w f) (a : ℝ) : Big z w (fun i => f i*a) := h.right (const z a)
theorem div_const (h : Big z w f) (a : ℝ) : Big z w (fun i => f i/a) :=
  (h.mul_const a⁻¹).congr fun _ => (div_eq_mul_inv _ _).symm

theorem sum {ι : Type*} [Fintype ι] {F : Ω → ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : ∀ j, Big z w (fun i => F i j)) :
    Big z w (fun i => ∑ j, F i j) := by
  classical
  suffices ∀ s : Finset ι, Big z w (fun i => ∑ j ∈ s, F i j) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using zero z hw
  | @insert j s a ih =>
    simp only [Finset.sum_insert a]
    exact (h j).add ih

theorem finite {ι : Type*} [Fintype ι] [Nonempty ι] {F : Ω → ι → ℝ}
    (h : ∀ j, Big z w (fun i => F i j)) : Big z w (fun i => ∑ j, F i j) :=
  sum (h (Classical.arbitrary ι)).weight h

theorem uniform {ι : Type*} [Finite ι] {F : ι → Ω → ℝ}
    (h : ∀ j, Big z w (F j)) : ∃ K ≥ 1, ∀ j, Bounds z w (F j) K := by
  choose k hk using h
  obtain ⟨K,hK⟩ := (Set.finite_range k).bddAbove
  exact ⟨max 1 K,le_max_left _ _,fun j =>
    (hk j).enlarge ((hK (mem_range_self j)).trans (le_max_right _ _))⟩

end Big
end Ricci5.Kummer.Projection
