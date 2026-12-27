import Ricci5.KummerA2AxisChart

/-! # Concrete periodic model for the unit four-torus times the unit circle -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def unitPeriods : AddSubgroup E where
  carrier := {v | ∀ i, ∃ n : ℤ, v i = n}
  add_mem' := by
    intro x y h k i
    obtain ⟨a,u⟩ := h i
    obtain ⟨b,v⟩ := k i
    exact ⟨a+b,by simp [u,v]⟩
  zero_mem' := fun i => ⟨0,by simp⟩
  neg_mem' := by
    intro x h i
    obtain ⟨a,u⟩ := h i
    exact ⟨-a,by simp [u]⟩

def floors (x : E) : E := WithLp.toLp 2 (fun i : Ix => (⌊x i⌋:ℝ))

theorem floors_mem (x : E) : floors x ∈ unitPeriods :=
  fun i => ⟨⌊x i⌋,rfl⟩

theorem unit_domain (x : E) : ‖x-floors x‖ ≤ 5 := by
  rw [PiLp.norm_eq_of_L2,Real.sqrt_le_left (by norm_num)]
  calc
    _ ≤ ∑ _ : Ix, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      change ‖Int.fract (x i)‖^2 ≤ 1
      rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
      exact pow_le_one₀ (Int.fract_nonneg _) (Int.fract_lt_one _).le
    _ ≤ (5:ℝ)^2 := by norm_num [Ix]

theorem unit_sep (v : E) (h : v ∈ unitPeriods) (p : normalPart v ≠ 0) :
    1 ≤ ‖normalPart v‖ := by
  by_contra! a
  apply p
  ext i
  obtain ⟨n,e⟩ := h i
  rw [normal_apply,e]
  by_cases j : i=0
  · simp [j]
  have g := (PiLp.norm_apply_le (normalPart v) i).trans_lt a
  rw [normal_apply,ite_eq_right j,e,Real.norm_eq_abs] at g
  have u : n = 0 := by
    by_contra l
    exact (not_lt.mpr (by exact_mod_cast Int.one_le_abs l : (1:ℝ) ≤ |(n:ℝ)|)) g
  simp [u]

def unitCover : Cover where
  Λ := unitPeriods
  marks := unitPeriods
  contains := le_rfl
  fixed := fun _ h => Or.inl h
  R := 5
  size := by norm_num
  bounded := fun x => ⟨floors x,floors_mem x,unit_domain x⟩
  ι := 1/2
  injective := by norm_num
  separated := fun v h p => by simpa using unit_sep v h p

end Ricci5.Kummer.AxisHeat
