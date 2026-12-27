import Ricci5.KummerA5Budget

/-! # Full estimates for a smooth homogeneous chain using four spatial derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {D : Set Point} {r M q : ℝ} {V : Chain}

theorem Caloric.dx (a : Caloric p V) (j : ℕ) :
    Spatial p (V j) (V (j+1)) := fun _ _ _ => a.space _ _ _
theorem Caloric.dt (a : Caloric p V) (j : ℕ) :
    Temporal p (V j) (p.a • V (j+2)) := fun _ _ _ => (a.time _ _ _).hasDerivWithinAt

def fullPrice (p : Params) (M : ℝ) :=
  2*(M+p.a*M) + (0+p.a*(2*(M+p.a*M)))

theorem fullPrice_nn (p : Params) (d : 0 ≤ M) : 0 ≤ fullPrice p M := by
  have := p.speed; unfold fullPrice; positivity

theorem Caloric.full (a : Caloric p V) (d : 0 < r) (m : 0 ≤ M) (s : Rect p D)
    (u : ∀ j ≤ 4, Bdd D (V j) (M*r^(q-(j:ℝ)))) :
    Full D (bundle p V) p.α q r (fullPrice p M) := by
  have v := p.speed
  have h := partial_of_smooth (V:=V) (q:=q) (M:=M+p.a*M) d (by positivity) s (a.dx 2)
    (W:=fun j => p.a • V (j+2)) (fun j _ => a.dt j)
  have x : Partial D V p.α q r (2*(M+p.a*M)) := by
    apply h
    · intro j l; exact (u j (by omega)).mono (by gcongr; exact le_add_of_nonneg_right (by positivity))
    intro j l
    apply ((u (j+2) (by omega)).smul p.a).mono
    rw [abs_of_pos v,show q-((j+2:ℕ):ℝ) = q-j-2 by push_cast; ring,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left m) (by positivity)
  have b : Partial D (chain (bundle p V)) p.α q r (2*(M+p.a*M)) := by
    apply x.congr
    intro j l; interval_cases j <;> exact fun _ _ => rfl
  exact b.complete d (by positivity) (Source.zero _ _ _ _) le_rfl
    (fun x _ => congrFun (heat_bundle p V) x)

theorem SmoothHeat.global (a : SmoothHeat p V) (b : ∀ j, periodic p (V j)) :
    ∃ M : ℝ, 0 ≤ M ∧ GlobalU p (bundle p V) M := by
  obtain ⟨M,h,d⟩ := a.global_bound b 4
  refine ⟨_,fullPrice_nn p h.le, a.full zero_lt_one h.le (rect_strip _) ?_⟩
  simpa using d

theorem fourier_global (p : Params) (b : Pattern) (v : Coeff p) :
    ∃ M : ℝ, 0 ≤ M ∧ GlobalU p (bundle p (fourier p b v)) M :=
  (fourier_smooth _ _ _).global (fourier_periodic _ _ _)

end Ricci5.Kummer.Terminal
