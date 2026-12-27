import Ricci5.KummerGaugeBoundBound

/-! # The global scalar observable and a lower bound from local heat coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.GaugeBound

open LocalMetric LocalMetric.ShiftedSlice
local notation "∂₀" => partialDeriv
local notation "Γ" => christoffel
local notation "R₀" => curvatureMatrix
local notation "C₀" => connectionMatrix
variable {g : MetricField} {f h : Space5 → ℝ} {x : Space5} {i j k l a b : Index5}

open Motion
open ScalarFlow
variable {u v : Family} {z y : Z} {t : ℝ}

variable {F G : Z → ℝ} {c T s C D K : ℝ}

open World
variable {X : Type*} [TopologicalSpace X] {r : HeatAtlas X (Ioo 0 T)}
  {A : Tile X} {p : ℝ × X} {H J : ℝ × X → ℝ}

def value (r : HeatAtlas X (Ioo 0 T)) (p : ℝ × X) : ℝ :=
  if h : p.1 ∈ Ioo 0 T then
    let A := (r.covers p h).choose
    curvature A.metric (A.chart p)
  else 0

theorem read (m : A ∈ r.tiles) (a : z.1 ∈ Ioo 0 T) (l : z ∈ A.target) :
    value r (A.point z) = curvature A.metric z := by
  have k : (A.point z).1 ∈ Ioo 0 T := a
  simp only [value,dite_eq_left k]
  let B := (r.covers (A.point z) k).choose
  have w : B ∈ r.tiles ∧ A.point z ∈ B.source := (r.covers (A.point z) k).choose_spec
  exact (r.overlap _ m _ w.1 _ l w.2).metric.scalar.symm

theorem value_germ (m : A ∈ r.tiles) (a : z.1 ∈ Ioo 0 T) (l : z ∈ A.target) :
    value r ∘ A.point =ᶠ[𝓝 z] curvature A.metric := by
  filter_upwards [A.openT.mem_nhds l,continuousAt_fst.eventually (isOpen_Ioo.mem_nhds a)]
    with y v b
  exact read m b v

theorem local_test (m : A ∈ r.tiles) (a : z.1 ∈ Ioo 0 T) (l : z ∈ A.target) :
    Test (value r ∘ A.point) z ∧
    cost A.metric (value r ∘ A.point) z = 2 * energy (A.metric z.1) z.2 := by
  have e := value_germ m a l
  have q : ∀ᶠ y in 𝓝 z, Gauged A.metric y :=
    (A.openT.eventually_mem l).mono (r.gauged _ m)
  have h := q.self_of_nhds
  have d : ScalarFlow.Smooth A.metric z := ⟨h.positive,h.smooth⟩
  exact ⟨(Test.of_smooth d.scalar).change e,(cost_congr _ e).trans (scalar_cost q)⟩

theorem lower (r : HeatAtlas X (Ioo 0 T)) : Upper r (fun p => -1 * value r p) 0 := by
  intro p h
  obtain ⟨A,m,v⟩ := r.covers p h
  have l := A.maps v
  obtain ⟨a,b⟩ := local_test m h l
  refine ⟨A,m,A.chart p,l,A.inv v,a.scale _,?_⟩
  exact (a.cost_scale A.metric (-1)).trans_le (by
    rw [b]
    have e := ScalarFlow.nonneg (g:=A.metric _) (x:=(A.chart p).2) (r.gauged _ m _ l).positive
    linarith only [e])

end Ricci5.GaugeBound
