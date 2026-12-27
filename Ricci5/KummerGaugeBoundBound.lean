import Ricci5.KummerGaugeBoundTouch

/-! # Uniform estimates without continuity at either time endpoint -/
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

theorem Upper.uniform [CompactSpace X] (b : Upper r H D) (a : s ∈ Ioo 0 T) :
    ∃ B, ∀ t ∈ Ico s T, ∀ x : X, H (t,x) ≤ B := by
  have d : Continuous (fun x : X => H (s,x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (b.cont (p:=(s,x)) a).comp (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨B,w⟩ := (isCompact_range d).bddAbove
  refine ⟨B+(|D|+1)*T,?_⟩
  intro t h x
  have l (q : ℝ × X) (m : q ∈ Icc s t ×ˢ (univ : Set X)) :
      q.1 ∈ Ioo 0 T := ⟨a.1.trans_le m.1.1,m.1.2.trans_lt h.2⟩
  have c : ContinuousOn (slope H D) (Icc s t ×ˢ univ) :=
    (show ContinuousOn H (Icc s t ×ˢ univ) from
      fun q j => (b.cont (l q j)).continuousWithinAt).sub
      (continuousOn_const.mul continuous_fst.continuousOn)
  have i : (t,x) ∈ Icc s t ×ˢ (univ : Set X) := ⟨⟨h.1,le_rfl⟩,mem_univ _⟩
  obtain ⟨⟨v,y⟩,u,m⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn ⟨_,i⟩ c
  have e : v = s := b.initial u.1.1 u.1.2 (l _ u) m
  subst v
  have k : H (t,x) - (D+1)*t ≤ H (s,y) - (D+1)*s := m i
  have r : H (s,y) ≤ B := w (mem_range_self y)
  have o := mul_le_mul (add_le_add (le_abs_self D) (le_refl 1))
    (show t-s ≤ T by linarith [a.1,h.2]) (sub_nonneg.mpr h.1) (by positivity)
  linarith only [k,r,o]

theorem Test.change (h : Test F z) (e : G =ᶠ[𝓝 z] F) : Test G z := by
  have a : ContinuousAt (fun t => (t,z.2)) z.1 := by fun_prop
  have b : ContinuousAt (fun x => (z.1,x)) z.2 := by fun_prop
  exact ⟨h.cont.congr e.symm,h.time.congr_of_eventuallyEq (a.eventually e),
    h.space.congr_of_eventuallyEq (b.eventually e)⟩

theorem cost_congr (u : Family) (e : G =ᶠ[𝓝 z] F) : cost u G z = cost u F z := by
  have a : ContinuousAt (fun t => (t,z.2)) z.1 := by fun_prop
  have b : ContinuousAt (fun x => (z.1,x)) z.2 := by fun_prop
  have p : (fun t => G (t,z.2)) =ᶠ[𝓝 z.1] fun t => F (t,z.2) := a.eventually e
  have q : sl G z.1 =ᶠ[𝓝 z.2] sl F z.1 := b.eventually e
  simp only [cost,clock,p.deriv_eq,HeatGauge.lap]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (_ * ·) ((SpatialJet.second j i).eval_congr q)

end Ricci5.GaugeBound
