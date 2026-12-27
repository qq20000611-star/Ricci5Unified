import Ricci5.KummerWorldAtlas

/-! # Horizontal paths in a stationary spacetime atlas -/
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

def Tile.line (A : Tile X) (x : Space5) (s : ℝ) : X := A.read (s,x)

def Horizontal (L : Atlas X U) (f : ℝ → X) (t : ℝ) :=
  ∃ A ∈ L.tiles, ∃ x, (t,x) ∈ A.target ∧ f =ᶠ[𝓝 t] A.line x

theorem Tile.line_near (h : (t,x) ∈ A.target) :
    ∀ᶠ u in 𝓝 t, (u,x) ∈ A.target :=
  (show ContinuousAt (fun u : ℝ => (u,x)) t by fun_prop).eventually (A.openT.mem_nhds h)

theorem Tile.line_at (h : (t,x) ∈ A.target) : ContinuousAt (A.line x) t :=
  (A.inverse.continuousAt (A.openT.mem_nhds h)).comp (f:=fun u : ℝ => (u,x))
    (show ContinuousAt (fun u : ℝ => (u,x)) t by fun_prop)

theorem Horizontal.continuous (h : Horizontal L f t) : ContinuousAt f t := by
  obtain ⟨A,_,x,l,p⟩ := h
  exact (Tile.line_at l).congr p.symm

theorem Horizontal.congr (h : Horizontal L f t) (e : g =ᶠ[𝓝 t] f) : Horizontal L g t := by
  obtain ⟨A,m,x,l,p⟩ := h
  exact ⟨A,m,x,l,e.trans p⟩

theorem Atlas.line_change (m : A ∈ L.tiles) (n : B ∈ L.tiles) (h : (t,x) ∈ A.target)
    (b : A.point (t,x) ∈ B.source) :
    A.line x =ᶠ[𝓝 t] B.line (B.code (A.point (t,x))) := by
  have w : ∀ᶠ u in 𝓝 t, A.point (u,x) ∈ B.source :=
    (continuousAt_id.prodMk (Tile.line_at h)).eventually (B.openS.mem_nhds b)
  obtain ⟨ε,p,d⟩ := Metric.mem_nhds_iff.mp ((Tile.line_near h).and w)
  let Y (u : ℝ) := A.trans B (u,x)
  have r u (v : u ∈ ball t ε) : HasDerivAt Y 0 u :=
    (L.overlap A m B n (u,x) (d v).1 (d v).2).stationary
  filter_upwards [Metric.ball_mem_nhds t p] with u v
  have q : B.code (A.point (t,x)) = B.code (A.point (u,x)) :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
      (fun i j => (r i j).differentiableAt.differentiableWithinAt)
      (fun i j => (r i j).deriv) (mem_ball_self p) v
  rw [q]
  exact (B.left _ (d v).2).symm

theorem Horizontal.in_tile (h : Horizontal L f t) (m : A ∈ L.tiles) (l : (t,f t) ∈ A.source) :
    f =ᶠ[𝓝 t] A.line (A.code (t,f t)) := by
  obtain ⟨B,n,x,u,e⟩ := h
  rw [e.eq_of_nhds] at l ⊢
  exact e.trans (Atlas.line_change n m u l)

end Ricci5.World
