import Ricci5.KummerMarkChoice

/-! # Uniform mixed derivative bounds on compact normalized charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

theorem bounded {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (k : IsCompact K)
    {f : E → F} (g : ∀ z ∈ K, ContDiffAt ℝ ∞ f z) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ‖iteratedFDeriv ℝ n f z‖ ≤ C := by
  have h : ContinuousOn (fun z => ‖iteratedFDeriv ℝ n f z‖) K := fun z d =>
    ((g z d).differentiableAt_iteratedFDeriv
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))).continuousAt.norm.continuousWithinAt
  obtain ⟨C,H⟩ := k.bddAbove_image h
  exact ⟨max 0 C,le_max_left _ _,fun _ d => (H (mem_image_of_mem _ d)).trans (le_max_right _ _)⟩

abbrev Point := Spin × C2 × C2 × Spin

def window (s : Set C2) : Set Point :=
  directions ×ˢ s ×ˢ Metric.closedBall (0:C2) 1 ×ˢ Metric.closedBall (0:Spin) 1

theorem window_compact {s : Set C2} (h : IsCompact s) : IsCompact (window s) :=
  directions_compact.prod (h.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))

def data (z : Point) :=
  (length z.1 z.2.1 z.2.2.1,generator z.1 z.2.2.2 z.2.1)

def tail (z : ℝ × Point) :=
  (metricTail z.2.1 z.1 z.2.2.1 z.2.2.2.1,vectorTail z.2.1 z.2.2.2.2 z.1 z.2.2.1)

variable [FlatShape]

theorem data_bounds {s : Set C2} (h : IsCompact s) (p : ∀ x ∈ s, 0 < flatNorm x) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ window s, ‖iteratedFDeriv ℝ n data z‖ ≤ C := by
  apply bounded (window_compact h)
  intro z k
  have m := allowed k.1
  exact (length_smooth (f:=Prod.fst) (A:=fun z : Point => z.2.1) m (p _ k.2.1)
    contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd.fst).prodMk
    (generator_smooth m contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd.snd)

theorem tail_bounds (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc (0:ℝ) 1 ×ˢ window Annular.centers,
      ‖iteratedFDeriv ℝ n tail z‖ ≤ C := by
  apply bounded (isCompact_Icc.prod (window_compact Annular.centers_compact))
  intro z k
  have i : 0 < flatNorm z.2.2.1 := (by norm_num : (0:ℝ) < 1/2).trans_le k.2.2.1.1
  exact tail_smooth (f:=fun z : ℝ × Point => z.2.1) (A:=fun z => z.2.2.1)
    (g:=fun z => z.2.2.2.2) (B:=fun z => z.2.2.2.1) (c:=Prod.fst) (allowed k.2.1)
    i k.1.1 contDiffAt_snd.fst contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd.snd
    contDiffAt_snd.snd.snd.fst contDiffAt_fst

end Ricci5.Mark
