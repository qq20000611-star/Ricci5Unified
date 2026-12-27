import Ricci5.KummerWeldStatic

/-! # The full two-jet of the transition between product charts -/
set_option maxHeartbeats 150000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Weld

open Kummer Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp Frame up Shift Change Dual christ)
open Canvas (Room frame)
open Channel (Law)
open AtlasHeat Parametrix
open HeatJet (Row)
variable {T α : ℝ} {G N : State} {a b : Law} {z w : Y} {c : Change Room}
    {φ ψ : Ix → Field} {i j : Ix}

open Kummer.CanonicalForm (C2)
open BaseMetric (placed height lateral)
open Canvas (point Bridge recast)
open Upgrade (slide)
variable {a₀ : E} {τ : Transition a₀} {σ : ℝ} {f : C2 → C2} {t : ℝ}

theorem second_line {M : Room → Room} {p : Room} (r : ContDiffAt ℝ 3 M p)
    (i j l : Ix) :
    HasDerivAt (fun t : ℝ => frame.l i (fderiv ℝ M (p+t • frame.e j) (frame.e l)))
      (frame.l i (fderiv ℝ (fderiv ℝ M) p (frame.e j) (frame.e l))) 0 := by
  let ξ (s : ℝ) := p+s • frame.e j
  have o : HasDerivAt ξ (frame.e j) 0 := by
    simpa [ξ] using ((hasDerivAt_id' (0:ℝ)).smul_const (frame.e j)).const_add p
  have d := (r.fderiv_right (m:=2) (by norm_num)).differentiableAt (by norm_num)
  have v := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 o (by simp [ξ])
  exact (frame.l i).hasFDerivAt.comp_hasDerivAt 0 (Residual.evald v (frame.e l))

theorem matching (e₀ : Bridge τ σ f) (r : ContDiffAt ℝ 3 (Mount.map σ f) (0,lateral a₀))
    (m : (t,a₀) ∈ slab T) (k : ∀ i, Second T α (coords τ.φ i) (t,a₀)) :
    Matches T (coords τ.φ) (t,a₀) (Residual.change r (recast τ.L) e₀.jac) := by
  constructor
  · exact stationary _ _ _
  · funext i j
    rw [Bochner.jacobian,jac_entry (τ.smooth.differentiableAt (by norm_num)),←τ.jac]
    change _ = frame.l i (placed.symm (τ.L (placed (frame.e j))))
    rw [unit_vec,placed_at]
    rfl
  intro i j l
  let p : Room := (0,lateral a₀)
  let ξ (s : ℝ) := p+s • frame.e j
  have o : HasDerivAt ξ (frame.e j) 0 := by
    simpa [ξ] using ((hasDerivAt_id' (0:ℝ)).smul_const (frame.e j)).const_add p
  have u := second_line r i j l
  have s := Render.spatial_rate (((k i).space l).near.self_of_nhdsWithin m) j
  apply s.unique
  apply u.congr_of_eventuallyEq
  have a : Tendsto ξ (𝓝 0) (𝓝 (0,lateral a₀)) := by
    simpa [ξ,p] using o.continuousAt.tendsto
  filter_upwards [a.eventually e₀.diff,(a.eventually ((Canvas.near a₀).eventually
    (τ.smooth.eventually (by simp))))] with b w y
  have q := w (frame.e l)
  have x : point (height a₀) (ξ b) = (slide j b (t,a₀)).2 := walk (t,a₀) j b
  rw [unit_vec,x] at q
  rw [x] at y
  rw [jac_entry (y.differentiableAt (by norm_num))]
  exact (placed_at (fderiv ℝ τ.φ (slide j b (t,a₀)).2 (e l)) i).symm.trans (congrArg (frame.l i) q)

end Ricci5.Weld
