import Ricci5.KummerForwardLocal

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Pointwise, scaled Hölder estimates for two metrics and their difference.
The same distance parameter is retained through products and contractions. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel

structure PairedBox (S : Set E) (t α ε : ℝ) (f g : E → ℝ) (K : ℝ) : Prop where
  left : Box S t α f K
  right : Box S t α g K
  diff : Box S t α (fun x => f x - g x) (K * ε)

structure MetricPair (m n : MetricField) (S : Set E) (t α ε K : ℝ) : Prop where
  scale : 0 ≤ t
  small : 0 ≤ ε
  regLeft : ∀ x ∈ S, RegularAt m x
  regRight : ∀ x ∈ S, RegularAt n x
  inverseLeft : ∀ x ∈ S, ∀ i k : I, |(m x)⁻¹ i k| ≤ K
  inverseRight : ∀ x ∈ S, ∀ i k : I, |(n x)⁻¹ i k| ≤ K
  value : ∀ i k, PairedBox S t α ε (fun x => m x i k) (fun x => n x i k) K
  first : ∀ i k a, PairedBox S t α ε
    (D (fun x => m x i k) a) (D (fun x => n x i k) a) K
  second : ∀ i k a b, PairedBox S t α ε
    (D (D (fun x => m x i k) a) b) (D (D (fun x => n x i k) a) b) K

structure ConnectionPair (m n : MetricField) (S : Set E) (t α ε L : ℝ) : Prop where
  scale : 0 ≤ t
  small : 0 ≤ ε
  inverse : ∀ i k, PairedBox S t α ε (fun x => (m x)⁻¹ i k) (fun x => (n x)⁻¹ i k) L
  gamma : ∀ l i k, PairedBox S t α ε (fun x => Γ m x l i k) (fun x => Γ n x l i k) L
  derivative : ∀ l i k j, PairedBox S t α ε
    (D (fun z => Γ m z l i k) j) (D (fun z => Γ n z l i k) j) L

variable {S : Set E} {t α ε K L : ℝ} {f g u v : E → ℝ} {m n : MetricField}

theorem MetricPair.nonneg (h : MetricPair m n S t α ε K) : 0 ≤ K :=
  (h.value 0 0).left.nonneg

namespace PairedBox

theorem mono (h : PairedBox S t α ε f g K) (le : K ≤ L) (he : 0 ≤ ε) :
    PairedBox S t α ε f g L :=
  ⟨h.left.mono le, h.right.mono le, h.diff.mono (mul_le_mul_of_nonneg_right le he)⟩

theorem of_eqOn (h : PairedBox S t α ε f g K) (ef : EqOn f u S) (eg : EqOn g v S) :
    PairedBox S t α ε u v K :=
  ⟨h.left.of_eqOn ef, h.right.of_eqOn eg, h.diff.of_eqOn (fun _ hx => congrArg₂ (· - ·) (ef hx) (eg hx))⟩

private theorem minus (h : Box S t α f K) : Box S t α (fun x => -f x) K := by
  refine ⟨h.nonneg, fun x hx => by rw [abs_neg]; exact h.sup x hx, ?_⟩
  intro x hx y hy
  rw [show -f x - -f y = -(f x - f y) by ring, abs_neg]
  exact h.osc x hx y hy

theorem symm (h : PairedBox S t α ε f g K) : PairedBox S t α ε g f K :=
  ⟨h.right, h.left, (minus h.diff).of_eqOn (fun _ _ => by ring)⟩

theorem neg (h : PairedBox S t α ε f g K) :
    PairedBox S t α ε (fun x => -f x) (fun x => -g x) K :=
  ⟨minus h.left, minus h.right, (minus h.diff).of_eqOn (fun _ _ => by ring)⟩

theorem same (h : Box S t α f K) (he : 0 ≤ ε) : PairedBox S t α ε f f K := by
  have hn := mul_nonneg h.nonneg he
  refine ⟨h, h, hn, fun _ _ => by simpa using hn, ?_⟩
  intro x _ y _
  simpa using mul_nonneg hn (Real.rpow_nonneg (norm_nonneg (x-y)) α)

theorem const (c : ℝ) (he : 0 ≤ ε) :
    PairedBox S t α ε (fun _ => c) (fun _ => c) |c| := by
  refine same ⟨abs_nonneg _, fun _ _ => le_rfl, ?_⟩ he
  intro x _ y _
  simpa using mul_nonneg (abs_nonneg c) (Real.rpow_nonneg (norm_nonneg (x-y)) α)

theorem add (h : PairedBox S t α ε f g K) (k : PairedBox S t α ε u v L) (ht : 0 ≤ t) :
    PairedBox S t α ε (fun x => f x + u x) (fun x => g x + v x) (K+L) := by
  refine ⟨h.left.add k.left ht, h.right.add k.right ht, ?_⟩
  rw [add_mul]
  exact (h.diff.add k.diff ht).of_eqOn (fun _ _ => by ring)

theorem sub (h : PairedBox S t α ε f g K) (k : PairedBox S t α ε u v L) (ht : 0 ≤ t) :
    PairedBox S t α ε (fun x => f x - u x) (fun x => g x - v x) (K+L) :=
  h.add k.neg ht

theorem mul (h : PairedBox S t α ε f g K) (k : PairedBox S t α ε u v L) (ht : 0 ≤ t) :
    PairedBox S t α ε (fun x => f x * u x) (fun x => g x * v x) (4*K*L) := by
  have le : 2*K*L ≤ 4*K*L := by linarith [mul_nonneg h.left.nonneg k.left.nonneg]
  refine ⟨(h.left.mul k.left ht).mono le, (h.right.mul k.right ht).mono le, ?_⟩
  rw [show 4*K*L*ε = 2*(K*ε)*L + 2*K*(L*ε) by ring]
  exact ((h.diff.mul k.left ht).add (h.right.mul k.diff ht) ht).of_eqOn (fun _ _ => by ring)

theorem sum {p q : I → E → ℝ} (h : ∀ i, PairedBox S t α ε (p i) (q i) K) (ht : 0 ≤ t) :
    PairedBox S t α ε (fun x => ∑ i, p i x) (fun x => ∑ i, q i x) (4*K) := by
  refine ⟨Box.sum (fun i => (h i).left) ht, Box.sum (fun i => (h i).right) ht, ?_⟩
  rw [mul_assoc]
  exact (Box.sum (fun i => (h i).diff) ht).of_eqOn (fun x _ => Finset.sum_sub_distrib (fun i => p i x) (fun i => q i x))

end PairedBox
end Ricci5.Kummer.Schauder.SecondOrder
