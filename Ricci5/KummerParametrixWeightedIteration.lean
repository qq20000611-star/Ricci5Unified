import Ricci5.KummerParametrixWeight

/-! # Convergence in every prefix norm for a single global time iteration -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Parametrix

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word}

variable {I : Type*} {f g l : I → Field} {A : (I → Field) → I → Field}

variable {P₁ P₂ : I → Tower} {R : (I → Tower) → I → Field}

theorem Source.tail_limit {X : ℕ → I → Field}
    (e : ∀ n, Source T α (2*scale M n) (f-X n)) (i : I) (z : Y) :
    Tendsto (fun n => X n i z) atTop (𝓝 (f i z)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (scale_lim M).const_mul (2:ℝ)
  rw [mul_zero] at h
  apply squeeze_zero (fun _ => dist_nonneg) _ h
  intro n
  rw [dist_comm,Real.dist_eq]
  exact ((e n).valid i).bound z

namespace Graded

theorem limit (k : Fraction α) (p : 0 ≤ M) {X : ℕ → I → Field} (v : X 0 = 0)
    (s : ∀ n, Graded T α δ (scale M n) (X (n+1)-X n)) :
    ∃ Y, Graded T α δ (2*M) Y ∧ ∀ n, Graded T α δ (2*scale M n) (Y-X n) := by
  have e (n) : Source T α (scale (gain δ T*M) n) (X (n+1)-X n) := by
    simpa only [scale,mul_assoc] using (s n).full
  obtain ⟨Y,_,y⟩ := Source.limit k (mul_nonneg (gain_pos _ _).le p) v e
  suffices l : ∀ n, Graded T α δ (2*scale M n) (Y-X n) from ⟨Y,by simpa [v] using l 0,l⟩
  intro n
  have eq (t) : gain δ t*(2*scale M n) = 2*scale (gain δ t*M) n := by unfold scale; ring
  refine ⟨by unfold scale; positivity,by rw [eq]; exact y n,?_⟩
  intro t q
  let L := fun j => localize t (X j)
  have r (j) : Source t α (scale (gain δ t*M) j) (L (j+1)-L j) := by
    simpa only [clip_sub,L,scale,mul_assoc] using (s j).earlier t q
  have a : L 0 = 0 := by dsimp only [L]; rw [v,clip_zero]
  obtain ⟨Z,_,u⟩ := Source.limit k (mul_nonneg (gain_pos _ _).le p) a r
  have g : localize t Y = Z := by
    funext i z
    refine tendsto_nhds_unique (f:=fun n => L n i z) ?_ (Source.tail_limit u i z)
    by_cases c : z ∈ slab t
    · simp only [L,localize,ext_eq _ c]; exact Source.tail_limit y i z
    simp only [L,localize,ext_out _ c]; exact tendsto_const_nhds
  rw [eq,clip_sub,g]
  exact u n

theorem fixed (k : Fraction α) (b : Graded T α δ M (A 0))
    (c : ∀ ⦃f g N⦄, Graded T α δ (2*M) f → Graded T α δ (2*M) g →
      Graded T α δ N (f-g) → Graded T α δ (N/2) (A f-A g)) :
    ∃ f, Graded T α δ (2*M) f ∧ A f = f := by
  have n := b.nn
  let X := fun j : ℕ => A^[j] 0
  have z : Graded T α δ (2*M) (0:I → Field) := (zero _ _ k).mono (by positivity)
  have s (j) : Graded T α δ (2*M) (X j) ∧ Graded T α δ (scale M j) (X (j+1)-X j) := by
    induction j with
    | zero => exact ⟨z,by simpa [X] using b⟩
    | succ j ih =>
      have a := c ih.1 z (N:=2*M) (by simpa using ih.1)
      have m : Graded T α δ (2*M) (X (j+1)) := by
        simpa only [X,Function.iterate_succ_apply',sub_add_cancel,show 2*M/2+M=2*M by ring]
          using a.add b
      exact ⟨m,by simpa only [X,scale_succ,Function.iterate_succ_apply'] using c m ih.1 ih.2⟩
  obtain ⟨Y,d,l⟩ := limit k n (X:=X) rfl (fun j => (s j).2)
  refine ⟨Y,d,?_⟩
  funext i z
  have p (j) : Source T α (2*scale (gain δ T*M/2) j) (A Y-A (X j)) := by
    apply ((c d (s j).1 (l j)).full).mono
    unfold scale
    exact le_of_eq (by ring)
  have r (j) : Source T α (2*scale (gain δ T*M) j) (Y-X j) := by
    apply (l j).full.mono
    unfold scale
    exact le_of_eq (by ring)
  apply tendsto_nhds_unique (Source.tail_limit p i z)
  simpa only [X,Function.iterate_succ_apply',Function.comp_def] using
    (Source.tail_limit r i z).comp (tendsto_add_atTop_nat 1)

end Graded

end Ricci5.Parametrix
