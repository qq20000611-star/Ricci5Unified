import Ricci5.KummerA5Operations

/-! # Least admissible constants for closed parabolic estimates -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

abbrev Fields (ι : Type) := ι → Fn

def Converges {ι : Type} (u : ℕ → Fields ι) (v : Fields ι) :=
  ∀ i x, Tendsto (fun n => u n i x) atTop (𝓝 (v i x))

def Uniform {ι : Type} (u : ℕ → Fields ι) (v : Fields ι) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i x, |u n i x-v i x| ≤ ε

/-- A family of homogeneous estimates with a least nonnegative constant.
Both point values and the allowed constant may vary in the limit. -/
structure Reading (ι : Type) where
  test : Fields ι → ℝ → Prop
  zero : test 0 0
  mono : ∀ {v A B}, test v A → A ≤ B → test v B
  add : ∀ {v w A B}, test v A → test w B → test (v+w) (A+B)
  smul : ∀ {v A}, test v A → ∀ c : ℝ, test (c • v) (|c| * A)
  closed : ∀ {u v A B}, Converges u v → Tendsto A atTop (𝓝 B) →
    (∀ᶠ n in atTop, test (u n) (A n)) → test v B

namespace Reading
variable {ι : Type} (R : Reading ι) {v w : Fields ι} {A B : ℝ}

def costs (v : Fields ι) := {t : ℝ | 0 ≤ t ∧ R.test v t}
def FiniteAt (v : Fields ι) := (R.costs v).Nonempty
def price (v : Fields ι) := sInf (R.costs v)

theorem bounded (v : Fields ι) : BddBelow (R.costs v) := ⟨0,fun _ h => h.1⟩
theorem zero_cost : R.FiniteAt 0 := ⟨0,le_rfl,R.zero⟩
theorem nonneg (a : R.FiniteAt v) : 0 ≤ R.price v :=
  le_csInf a (fun _ h => h.1)
theorem le (d : 0 ≤ A) (h : R.test v A) : R.price v ≤ A :=
  csInf_le (R.bounded v) ⟨d,h⟩
theorem at_price (a : R.FiniteAt v) : R.test v (R.price v) := by
  obtain ⟨s,_,l,m⟩ := exists_seq_tendsto_sInf a (R.bounded v)
  exact R.closed (u:=fun _ => v) (fun _ _ => tendsto_const_nhds) l
    (Eventually.of_forall fun n => (m n).2)

theorem add_cost (a : R.FiniteAt v) (b : R.FiniteAt w) : R.FiniteAt (v+w) :=
  ⟨_,add_nonneg (R.nonneg a) (R.nonneg b),R.add (R.at_price a) (R.at_price b)⟩
theorem smul_cost (a : R.FiniteAt v) (c : ℝ) : R.FiniteAt (c • v) :=
  ⟨_,mul_nonneg (abs_nonneg c) (R.nonneg a),R.smul (R.at_price a) c⟩

@[simp] theorem price_zero : R.price 0 = 0 :=
  le_antisymm (R.le le_rfl R.zero) (R.nonneg R.zero_cost)

theorem price_add (a : R.FiniteAt v) (b : R.FiniteAt w) :
    R.price (v+w) ≤ R.price v + R.price w :=
  R.le (add_nonneg (R.nonneg a) (R.nonneg b)) (R.add (R.at_price a) (R.at_price b))

theorem price_smul_le (a : R.FiniteAt v) (c : ℝ) :
    R.price (c • v) ≤ |c| * R.price v :=
  R.le (mul_nonneg (abs_nonneg _) (R.nonneg a)) (R.smul (R.at_price a) c)

theorem price_smul (a : R.FiniteAt v) (c : ℝ) : R.price (c • v) = |c| * R.price v := by
  by_cases d : c = 0
  · simp [d]
  apply le_antisymm (R.price_smul_le a c)
  have h := R.price_smul_le (R.smul_cost a c) c⁻¹
  rw [inv_smul_smul₀ d,abs_inv,←div_eq_inv_mul] at h
  rw [mul_comm]
  exact (le_div_iff₀ (abs_pos.mpr d)).mp h

end Reading

end Ricci5.Kummer.Terminal
