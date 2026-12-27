import Ricci5.KummerCylinderSystem

/-! # Passage to a derivative at a boundary point of a convex set -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

theorem derivative_limit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {p : X} {u : I → X → ℝ} {v : X → ℝ} {L : X →L[ℝ] ℝ}
    {d : I → X → X →L[ℝ] ℝ} [l.NeBot] (a : p ∈ S) (b : Convex ℝ S)
    (c : ∀ᶠ y in 𝓝[S] p, Tendsto (fun i => u i y) l (𝓝 (v y)))
    (e : ∀ᶠ w in l ×ˢ 𝓝[S] p, HasFDerivWithinAt (u w.1) (d w.1 w.2) S w.2)
    (g : Tendsto (Function.uncurry d) (l ×ˢ 𝓝[S] p) (𝓝 L)) :
    HasFDerivWithinAt v L S p := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro r h
  obtain ⟨A,j,B,k,m⟩ := Filter.mem_prod_iff.mp
    (e.and (g.eventually (closedBall_mem_nhds _ h)))
  obtain ⟨R,t,w⟩ := Metric.mem_nhdsWithin_iff.mp k
  let D := ball p R ∩ S
  have q : Convex ℝ D := (convex_ball p R).inter b
  have z : p ∈ D := ⟨mem_ball_self t,a⟩
  have o : D ∈ 𝓝[S] p := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ t))
    self_mem_nhdsWithin
  filter_upwards [o,c] with y l₁ l₂
  have u₀ := c.self_of_nhdsWithin a
  apply le_of_tendsto (((l₂.sub u₀).sub_const (L (y-p))).norm)
  filter_upwards [j] with n u₁
  have i (s) (r : s ∈ D) := m (show (n,s) ∈ A ×ˢ B from ⟨u₁,w r⟩)
  apply q.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f':=d n) (fun x v => (i x v).1.mono inter_subset_right) _ z l₁
  intro x v
  rw [←dist_eq_norm]
  exact (i x v).2

end Ricci5.Cylinder
