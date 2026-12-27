import Ricci5.KummerGaugeBoundTest
import Ricci5.KummerWorldEndpoint
import Ricci5.KummerBarrierComparison

/-! # Past contact in a time-preserving moving chart -/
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

def Upper (r : HeatAtlas X (Ioo 0 T)) (H : ℝ × X → ℝ) (D : ℝ) :=
  ∀ p : ℝ × X, p.1 ∈ Ioo 0 T → ∃ A ∈ r.tiles, ∃ z ∈ A.target, A.point z = p ∧
    Test (H ∘ A.point) z ∧ cost A.metric (H ∘ A.point) z ≤ D

theorem Upper.cont (b : Upper r H D) (h : p.1 ∈ Ioo 0 T) : ContinuousAt H p := by
  obtain ⟨A,_,z,m,e,d,_⟩ := b p h
  have v : p ∈ A.source := e ▸ A.reads m
  have k := A.chart_at v
  have a : A.chart p = z := by rw [← e,A.self m]
  have u : ContinuousAt (H ∘ A.point) (A.chart p) := a.symm ▸ d.cont
  exact (u.comp k).congr ((A.openS.eventually_mem v).mono fun y l =>
    (congrArg H (A.inv l)))

def slope (H : ℝ × X → ℝ) (D : ℝ) (p : ℝ × X) := H p - (D+1)*p.1

theorem past (a : s < z.1) (b : z.1 ≤ t)
    (d : Test (H ∘ A.point) z)
    (m : IsMaxOn (slope H D) (Icc s t ×ˢ univ) (A.point z)) :
    D+1 ≤ clock (H ∘ A.point) z := by
  have f := d.time.hasDerivAt.sub ((hasDerivAt_id' z.1).const_mul (D+1))
  rw [mul_one] at f
  have k := Kummer.FlatHeat.past_derivative a f.differentiableAt
    (fun r i => m (show A.point (r,z.2) ∈ Icc s t ×ˢ (univ : Set X) from
      ⟨⟨i.1,i.2.trans b⟩,mem_univ _⟩))
  rw [f.deriv] at k
  exact sub_nonneg.mp k

theorem space (a : z.1 ∈ Icc s t)
    (m : IsMaxOn (slope H D) (Icc s t ×ˢ univ) (A.point z)) :
    IsLocalMax (sl (H ∘ A.point) z.1) z.2 := by
  apply Eventually.of_forall
  intro x
  exact (sub_le_sub_iff_right ((D+1)*z.1)).mp
    (m (show A.point (z.1,x) ∈ Icc s t ×ˢ (univ : Set X) from ⟨a,mem_univ _⟩))

theorem Upper.initial (b : Upper r H D) (a : s ≤ p.1) (k : p.1 ≤ t)
    (h : p.1 ∈ Ioo 0 T) (m : IsMaxOn (slope H D) (Icc s t ×ˢ univ) p) : p.1 = s := by
  by_contra! e
  obtain ⟨A,l,z,u,w,d,j⟩ := b p h
  subst p
  have i : s < z.1 := lt_of_le_of_ne a (Ne.symm e)
  have n := past i k d m
  have c := nonpos d.space (space ⟨i.le,k⟩ m) (r.gauged _ l _ u).positive
  unfold cost at j
  linarith only [n,c,j]

end Ricci5.GaugeBound
