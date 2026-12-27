import Ricci5.KummerA5Gauge

/-! # The sum of the global and weighted supremum norms -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

/-- Admissibility includes the linear compatibility relations between slots.
It is imposed before taking the two norms. -/
structure Spec (ι : Type) where
  laws : Submodule ℝ (Fields ι)
  outer : Reading ι
  inner : Reading ι
  control : ∀ {v M}, v ∈ laws → 0 ≤ M → outer.test v M → ∀ i x, |v i x| ≤ M
  stable : ∀ {u : ℕ → Fields ι} {v}, (∀ n, u n ∈ laws) → Converges u v → Uniform u v → v ∈ laws

variable {ι : Type} (S : Spec ι)

def Spec.carrier : Submodule ℝ (Fields ι) where
  carrier := {v | v ∈ S.laws ∧ S.outer.FiniteAt v ∧ S.inner.FiniteAt v}
  add_mem' a b := ⟨S.laws.add_mem a.1 b.1,S.outer.add_cost a.2.1 b.2.1,
    S.inner.add_cost a.2.2 b.2.2⟩
  zero_mem' := ⟨S.laws.zero_mem,S.outer.zero_cost,S.inner.zero_cost⟩
  smul_mem' c _ a := ⟨S.laws.smul_mem c a.1,S.outer.smul_cost a.2.1 c,S.inner.smul_cost a.2.2 c⟩

/-- The wrapper gives the strong topology, independent of the product topology on raw fields. -/
def Space := ↥S.carrier
  deriving AddCommGroup, Module ℝ

namespace Space
variable {S}

def raw (v : Space S) : Fields ι := (show ↥S.carrier from v).val
theorem laws (v : Space S) : v.raw ∈ S.laws := (show ↥S.carrier from v).property.1
theorem outer (v : Space S) : S.outer.FiniteAt v.raw := (show ↥S.carrier from v).property.2.1
theorem inner (v : Space S) : S.inner.FiniteAt v.raw := (show ↥S.carrier from v).property.2.2
def ofBounds {v : Fields ι} {A B : ℝ} (a : v ∈ S.laws) (d : 0 ≤ A) (h : S.outer.test v A)
    (e : 0 ≤ B) (k : S.inner.test v B) : Space S :=
  (⟨v,a,⟨A,d,h⟩,⟨B,e,k⟩⟩ : ↥S.carrier)

@[ext] theorem ext {v w : Space S} (h : v.raw = w.raw) : v = w :=
  Subtype.ext h

@[simp] theorem raw_zero : (0 : Space S).raw = 0 := rfl
@[simp] theorem raw_add (v w : Space S) : (v+w).raw = v.raw + w.raw := rfl
@[simp] theorem raw_sub (v w : Space S) : (v-w).raw = v.raw - w.raw := rfl
@[simp] theorem raw_smul (c : ℝ) (v : Space S) : (c • v).raw = c • v.raw := rfl

instance : Norm (Space S) := ⟨fun v => S.outer.price v.raw + S.inner.price v.raw⟩
theorem norm_def (v : Space S) : ‖v‖ = S.outer.price v.raw + S.inner.price v.raw := rfl
theorem out_le (v : Space S) : S.outer.price v.raw ≤ ‖v‖ :=
  le_add_of_nonneg_right (S.inner.nonneg v.inner)
theorem in_le (v : Space S) : S.inner.price v.raw ≤ ‖v‖ :=
  le_add_of_nonneg_left (S.outer.nonneg v.outer)

theorem bound (v : Space S) (i : ι) (x : Point) : |v.raw i x| ≤ ‖v‖ :=
  (S.control v.laws (S.outer.nonneg v.outer) (S.outer.at_price v.outer) i x).trans v.out_le

theorem core : NormedSpace.Core ℝ (Space S) where
  norm_nonneg v := (S.outer.nonneg v.outer).trans v.out_le
  norm_smul c v := by
    rw [norm_def,raw_smul,S.outer.price_smul v.outer,S.inner.price_smul v.inner,
      norm_def,Real.norm_eq_abs,mul_add]
  norm_triangle v w := by
    rw [norm_def,raw_add,norm_def,norm_def,add_add_add_comm]
    exact add_le_add (S.outer.price_add v.outer w.outer) (S.inner.price_add v.inner w.inner)
  norm_eq_zero_iff v := by
    constructor
    · intro h; ext i x
      exact abs_nonpos_iff.mp ((v.bound i x).trans_eq h)
    rintro rfl; simp [norm_def]

instance : NormedAddCommGroup (Space S) := NormedAddCommGroup.ofCore core
instance : NormedSpace ℝ (Space S) := NormedSpace.ofCore core

theorem norm_le (v : Space S) {A B : ℝ} (d : 0 ≤ A) (h : S.outer.test v.raw A)
    (e : 0 ≤ B) (k : S.inner.test v.raw B) : ‖v‖ ≤ A+B :=
  add_le_add (S.outer.le d h) (S.inner.le e k)

theorem out (v : Space S) : S.outer.test v.raw ‖v‖ :=
  S.outer.mono (S.outer.at_price v.outer) v.out_le
theorem inn (v : Space S) : S.inner.test v.raw ‖v‖ :=
  S.inner.mono (S.inner.at_price v.inner) v.in_le

end Space

end Ricci5.Kummer.Terminal
