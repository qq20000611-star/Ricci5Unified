import Ricci5.KummerA2Exchange

/-! # Spatial cancellation at fixed source time, including the initial jump -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {K F G : Field} {b : ℝ} {z : Y} {i : Dir}


def freeze (F : Field) (x : E) (y : Y) := F (y.1,x)

theorem Data.freeze (h : Data F) (x : E) : Data (AxisHeat.freeze F x) := by
  obtain ⟨M,m,b⟩ := h.bound
  exact ⟨h.meas.comp (measurable_fst.prodMk measurable_const),M,m,fun y => b _⟩

theorem cancel (k : Kernel K) (f : Data F) (b₀ : 0 < b) (j : Ix) (z : Y) (x : E) :
    avg b (pd (some j) K) (freeze F x) z = 0 := by
  have a := avg_diff k (f.freeze x) b₀ (some j) z
  have r : HasDerivAt (fun t => avg b K (freeze F x) (line z (dir (some j)) t)) 0 0 :=
    (hasDerivAt_const (0:ℝ) (avg b K (freeze F x) z)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [avg,sample,freeze,line,dir])
  exact (mul_eq_zero.mp (a.unique r)).resolve_left (inv_ne_zero (pow_ne_zero _ b₀.ne'))

theorem cancelled_estimate (k : Kernel K) (f : Data F) (b₀ : 0 < b)
    (j : Ix) (z : Y) (M : ℝ) {n : ℕ}
    (h : ∀ y, |sample b F z y - sample b (freeze F z.2) z y| ≤ M * size y ^ n) :
    |avg b (pd (some j) K) F z| ≤ M * mass (pd (some j) K) n := by
  have u := k.pd (some j)
  have a := envelope u.zero u.smooth.continuous.measurable n M h
  simp only [mul_sub] at a
  rw [integral_sub (u.integrable f b z) (u.integrable (f.freeze z.2) b z)] at a
  change |avg b (pd (some j) K) F z - avg b (pd (some j) K) (freeze F z.2) z| ≤ _ at a
  rwa [cancel k f b₀,sub_zero] at a

end Ricci5.Kummer.AxisHeat
