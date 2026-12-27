import Ricci5.KummerWorldCurvature

/-! # Endpoint criterion on a compact spacetime atlas without a background Ricci flow -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.World

open Motion LocalMetric HeatGauge
variable {X : Type*} [TopologicalSpace X] {t s u T : ℝ}
  {p q : ℝ × X} {z y : Z} {x w : Space5} {a b : X}

variable {A B C : Tile X} {U : Set ℝ} {F G : Map}

open Metric
variable {f g : ℝ → X} {L : Atlas X U} {I K : Set ℝ}

variable {D : Strip X U} {σ : Space5 → X} {P Q : Space5 → Space5}

open scoped Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space5 M] [IsManifold 𝓘(ℝ,Space5) ∞ M]

theorem tendsto_shift (s T : ℝ) :
    Tendsto (fun t => t+s) (𝓝[<] (T-s)) (𝓝[<] T) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h : Tendsto (fun t => t+s) (𝓝 (T-s)) (𝓝 (T-s+s)) :=
      (continuous_id.add continuous_const).tendsto (T-s)
    rw [sub_add_cancel] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with t k
  exact lt_sub_iff_add_lt.mp (show t < T-s from k)

variable [CompactSpace X] [T2Space X] [CompactSpace M] [T2Space M]
  {r : HeatAtlas X (Ioo 0 T)} {K : ℝ}

theorem endpoint (l : Label r s M) (k : s ∈ Ioo 0 T) (b : Bounded r s K) (c : Escape r T) :
    FiniteMaximalBoundedScalarOn M := by
  obtain ⟨e⟩ := l.seed k isOpen_Ioo isPreconnected_Ioo
  have p := sub_pos.mpr k.2
  have steps (t : ℝ) (h : t ∈ Ico 0 (T-s)) : t+s ∈ Ioo 0 T :=
    ⟨add_pos_of_nonneg_of_pos h.1 k.1,lt_sub_iff_add_lt.mp h.2⟩
  have w : Tendsto (e.flow steps).peak (𝓝[<] (T-s)) atTop := by
    apply Filter.tendsto_atTop.mpr
    intro C
    filter_upwards [Ico_mem_nhdsLT p,(tendsto_shift s T).eventually (c C)] with t u h
    obtain ⟨A,m,x,v,j⟩ := h
    exact j.trans (e.peak steps u m v)
  obtain ⟨t,A,_,x,v,_⟩ := (c 0).exists
  have : Nonempty M := ⟨e.label.symm (A.read (t,x))⟩
  exact CurvatureConclusion.finite_maximal (g:=e.flow steps) (B:=K)
    ⟨fun _ h => e.bound steps b h,w,no_continuous_curvature_extension p w⟩ p

end Ricci5.World
