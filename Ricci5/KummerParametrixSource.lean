import Ricci5.KummerParametrixWindow

/-! # Completeness of uniformly controlled source arrays in the parabolic norm -/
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

structure Source (T α M : ℝ) (f : I → Field) : Prop where
  nn : 0 ≤ M
  valid : ∀ i, Rough T α M (f i)

namespace Source

theorem zero (T : ℝ) (k : Fraction α) : Source T α 0 (0 : I → Field) :=
  ⟨le_rfl,fun _ => ⟨k,le_rfl,fun _ _ => rfl,fun _ _ => by simp,fun _ _ _ _ _ _ _ => by simp⟩⟩

theorem mono (a : Source T α M f) (e : M ≤ N) : Source T α N f :=
  ⟨a.nn.trans e,fun i => ⟨(a.valid i).frac,a.nn.trans e,(a.valid i).off,
    (a.valid i).sup.mono e,(a.valid i).osc.mono e⟩⟩

theorem add (a : Source T α M f) (b : Source T α N g) : Source T α (M+N) (f+g) := by
  have n := add_nonneg a.nn b.nn
  exact ⟨n,fun i => ⟨(a.valid i).frac,n,by
    intro z x; simp [(a.valid i).off _ x,(b.valid i).off _ x],
    (a.valid i).sup.add (b.valid i).sup,(a.valid i).osc.add (b.valid i).osc⟩⟩

theorem sub (a : Source T α M f) (b : Source T α N g) : Source T α (M+N) (f-g) := by
  have n := add_nonneg a.nn b.nn
  exact ⟨n,fun i => ⟨(a.valid i).frac,n,by
    intro z x; simp [(a.valid i).off _ x,(b.valid i).off _ x],
    (a.valid i).sup.sub (b.valid i).sup,(a.valid i).osc.sub (b.valid i).osc⟩⟩

theorem eq_zero (a : Source T α 0 f) : f = 0 := by
  funext i z
  exact abs_nonpos_iff.mp ((a.valid i).bound z)

theorem step_lim {r : ℕ → ℝ} (step : ∀ n, |r (n+1) - r n| ≤ scale M n) :
    ∃ y, Tendsto r atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_geometric (1/2:ℝ) M (by norm_num)
  intro n
  rw [dist_comm,Real.dist_eq]
  exact step n

theorem step_bound {r : ℕ → ℝ} {y : ℝ} (t : Tendsto r atTop (𝓝 y))
    (step : ∀ n, |r (n+1) - r n| ≤ scale M n) (n : ℕ) :
    |y-r n| ≤ 2*scale M n := by
  have q (k : ℕ) : dist (r k) (r (k+1)) ≤ M*(1/2:ℝ)^k := by
    rw [dist_comm,Real.dist_eq]; exact step k
  rw [←Real.dist_eq,dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto (1/2:ℝ) M (by norm_num) q t n).trans_eq
    (by unfold scale; ring)

theorem limit (k : Fraction α) (p : 0 ≤ M) {X : ℕ → I → Field} (v : X 0 = 0)
    (s : ∀ n, Source T α (scale M n) (X (n+1) - X n)) :
    ∃ Y, Source T α (2*M) Y ∧ ∀ n, Source T α (2*scale M n) (Y-X n) := by
  choose Y t using fun i z => step_lim (M:=M) (r:=fun n => X n i z)
    (fun n => ((s n).valid i).bound z)
  suffices q : ∀ n, Source T α (2*scale M n) (Y-X n) from
    ⟨Y,by simpa [v] using q 0,q⟩
  intro n
  have m : 0 ≤ 2*scale M n := by unfold scale; positivity
  refine ⟨m,fun i => ⟨k,m,?_,?_,?_⟩⟩
  · intro z h
    have r (j : ℕ) : X j i z = 0 := by
      induction j with
      | zero => simp [v]
      | succ j ih => exact (sub_eq_zero.mp (((s j).valid i).off z h)).trans ih
    have u : Y i z = 0 := tendsto_nhds_unique (t i z) (by simp only [r]; exact tendsto_const_nhds)
    simp [u,r]
  · exact fun z _ => step_bound (t i z) (fun j => ((s j).valid i).bound z) n
  intro z x y a h d l
  have e (j) : |(X (j+1) i y-X (j+1) i z) - (X j i y-X j i z)| ≤ scale (M*h^α) j := by
    rw [sub_sub_sub_comm]
    exact (((s j).valid i).osc x a d l).trans_eq (by unfold scale; ring)
  have b := step_bound ((t i y).sub (t i z)) e n
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm]
  exact b.trans_eq (by unfold scale; ring)

end Source

end Ricci5.Parametrix
