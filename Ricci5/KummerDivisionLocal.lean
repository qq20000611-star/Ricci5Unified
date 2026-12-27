import Ricci5.KummerA1Integrate

/-! # Local parameter differentiation on the closed unit interval -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Division

open MeasureTheory Metric
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x : E} {t : ℝ} {f : E × ℝ → V}

abbrev unit := Icc (0:ℝ) 1

omit [NormedSpace ℝ E] in
theorem tube {P : E × ℝ → Prop}
    (h : ∀ t ∈ unit, ∀ᶠ z in 𝓝 (x,t), P z) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ unit, P (y,t) := by
  obtain ⟨U,B,m,_,l,r,k⟩ := generalized_tube_lemma (isCompact_singleton (x:=x))
    (show IsCompact unit from isCompact_Icc) (isOpen_interior (s:={p | P p})) (by
      rintro ⟨y,t⟩ ⟨e,d⟩
      have : y = x := e
      subst y
      exact mem_interior_iff_mem_nhds.mpr (h t d))
  filter_upwards [m.mem_nhds (l rfl)] with y a t b
  exact interior_subset (k ⟨a,r b⟩)

def diff (f : E × ℝ → V) (p : E × ℝ) :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem smooth {n : WithTop ℕ∞} (h : ContDiffAt ℝ (n+1) f (x,t)) :
    ContDiffAt ℝ n (diff f) (x,t) :=
  (h.fderiv_right (le_rfl : n+1 ≤ n+1)).clm_comp contDiffAt_const

theorem has (h : DifferentiableAt ℝ f (x,t)) :
    HasFDerivAt (fun y => f (y,t)) (diff f (x,t)) x :=
  h.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const t x))

omit [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem continuous (h : ∀ t ∈ unit, ContinuousAt f (x,t)) :
    ContinuousOn (fun t => f (x,t)) unit :=
  fun t m => ((h t m).comp (f:=fun r => (x,r)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

end Ricci5.Division
