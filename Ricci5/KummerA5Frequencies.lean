import Ricci5.KummerA5Weak
import Ricci5.KummerA5FiniteTrace
import Ricci5.KummerA5BoxNorm

/-! # Identifying the initial trace spaces with the two stated real Fourier spans -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def cosines (n : ℕ) : Set (ℝ → ℝ) :=
  {g | ∃ l : ℕ, l ≤ n ∧ g = fun x => Real.cos ((l:ℝ)*x)}
def sines (n : ℕ) : Set (ℝ → ℝ) :=
  {g | ∃ l : ℕ, 1 ≤ l ∧ l ≤ n ∧ g = fun x => Real.sin ((l:ℝ)*x)}

def harmonics (p : Params) : Pattern → Set (ℝ → ℝ)
  | .one => cosines p.m ∪ sines (p.m+1)
  | .pair _ _ => cosines p.k

theorem harmonic_modes (p : Params) (b : Pattern) (g : ℝ → ℝ) :
    g ∈ harmonics p b ↔ ∃ i, i ≤ p.k ∧ g = b.mode i := by
  cases b with
  | pair z h => simp only [harmonics,cosines,mem_ofPred_eq,Pattern.mode_pair]
  | one =>
    simp only [harmonics,cosines,sines,mem_union,mem_ofPred_eq,Params.k,Params.n]
    constructor
    · rintro (⟨i,h,rfl⟩|⟨i,h,u,rfl⟩)
      · exact ⟨2*i,by omega,(Pattern.mode_even i).symm⟩
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact ⟨2*l+1,by omega,by rw [Pattern.mode_odd,Nat.cast_succ]⟩
    rintro ⟨i,h,rfl⟩
    rcases show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega with c|c
    · exact .inl ⟨i/2,by omega,(congrArg Pattern.one.mode c).trans (Pattern.mode_even _)⟩
    exact .inr ⟨i/2+1,by omega,by omega,
      (congrArg Pattern.one.mode c).trans (by rw [Pattern.mode_odd,Nat.cast_add,Nat.cast_one])⟩

theorem modes_eq (p : Params) (b : Pattern) :
    modes p b = Submodule.span ℝ (harmonics p b) := by
  apply le_antisymm
  · rintro g ⟨v,rfl⟩
    have h : synth p b v = ∑ i, v i • b.mode i := by
      ext x; simp [synth,Finset.sum_apply]
    rw [h]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ((harmonic_modes _ _ _).mpr ⟨i,by omega,rfl⟩))
  apply Submodule.span_le.mpr
  intro g l
  obtain ⟨i,h,rfl⟩ := (harmonic_modes _ _ _).mp l
  exact mode_mem b h

theorem initial_span (p : Params) (b : Pattern) (U : Jet) :
    Initial p b U ↔ (fun x => U .v (p.t₀,x)) ∈ Submodule.span ℝ (harmonics p b) := by
  rw [Initial,modes_eq]

end Ricci5.Kummer.Terminal
