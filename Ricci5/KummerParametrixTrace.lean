import Ricci5.KummerParametrixWindow

/-! # Products pulled through chart transitions on their actual active sets -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Parametrix

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word}

/-- The transition map is only constrained at points where the
coefficient is active. Its arbitrary extension otherwise has no cost. -/
structure Transport (T L : ℝ) (F : Field) (Φ : Y → Y) : Prop where
  pos : 0 < L
  maps : ∀ z ∈ slab T, F z ≠ 0 → Φ z ∈ slab T
  near : ∀ ⦃z⦄, z ∈ slab T → F z ≠ 0 → ∀ ⦃y⦄, y ∈ slab T → F y ≠ 0 →
    ∀ ⦃r⦄, 0 < r → Near z y r → Near (Φ z) (Φ y) (L*r)

variable {L D Q : ℝ} {Φ : Y → Y}

theorem Transport.self (T : ℝ) (F : Field) : Transport T 1 F id :=
  ⟨one_pos,fun _ h _ => h,fun _ _ _ _ _ _ _ _ p => by simpa using p⟩

theorem Transport.sup (e : Transport T L F Φ) (a : Bdd (slab T) F M) (b : Bdd (slab T) G N)
    (m : 0 ≤ M) (n : 0 ≤ N) :
    Bdd (slab T) (fun z => F z * G (Φ z)) (M*N) := by
  intro z x
  by_cases k : F z = 0
  · simpa [k] using mul_nonneg m n
  rw [abs_mul]
  exact mul_le_mul (a _ x) (b _ (e.maps z x k)) (abs_nonneg _) m

theorem Transport.osc (e : Transport T L F Φ) (a : Bdd (slab T) F M)
    (b : Osc (slab T) F α D) (g : Bdd (slab T) G N) (p : Osc (slab T) G α Q)
    (m : 0 ≤ M) (q : 0 ≤ Q) :
    Osc (slab T) (fun z => F z * G (Φ z)) α (M*Q*L^α + D*N) := by
  have l := e.pos
  have t (z y : Y) (x : z ∈ slab T) (v : y ∈ slab T) (h : F z = 0)
      (r : ℝ) (d : 0 < r) (u : Near z y r) :
      |F y * G (Φ y) - F z * G (Φ z)| ≤ (M*Q*L^α+D*N)*r^α := by
    have j := b x v d u
    rw [h,sub_zero] at j
    rw [h,zero_mul,sub_zero,abs_mul]
    have o : 0 ≤ D*r^α := (abs_nonneg _).trans j
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (by positivity : 0 ≤ r^α))
    by_cases k : F y = 0
    · have n : 0 ≤ N := (abs_nonneg _).trans (g z x)
      rw [k,abs_zero,zero_mul,mul_right_comm]
      exact mul_nonneg o n
    rw [mul_right_comm D]
    exact mul_le_mul j (g _ (e.maps _ v k)) (abs_nonneg _) o
  intro z x y v r d u
  by_cases h : F z = 0
  · exact t z y x v h r d u
  by_cases k : F y = 0
  · rw [abs_sub_comm]; exact t y z v x k r d u.symm
  have s := p (e.maps z x h) (e.maps y v k) (mul_pos l d) (e.near x h v k d u)
  rw [show F y * G (Φ y) - F z * G (Φ z) =
    F y * (G (Φ y)-G (Φ z)) + (F y-F z)*G (Φ z) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have j := b x v d u
  exact (add_le_add (mul_le_mul (a _ v) s (abs_nonneg _) m)
    (mul_le_mul j (g _ (e.maps z x h)) (abs_nonneg _) ((abs_nonneg _).trans j))).trans_eq
      (by rw [Real.mul_rpow l.le d.le]; ring)

end Ricci5.Parametrix
