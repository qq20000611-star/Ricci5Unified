import Ricci5.KummerFluxControl
import Ricci5.KummerFluxContraction

/-! # The normalized Ricci energy has a finite limit -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

set_option synthInstance.maxSize 6000
open Kummer Kummer.CanonicalForm Kummer.Residual
open Kummer.AxisHeat (Ix)
open Canvas (Room frame)
open Pencil (Sheet Stroke Input Positive)
variable {G H : Input C2} {g h : Jet Room} {b : Sharp Room} {s r : ℝ}
    {u w : Stroke} {K : Sheet C2} {p : C2} {x y : Room}
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {M : Reduction.Model D} {e : D} {c : D × ℝ}
    {I : Type} {f : Filter I} {P : I → D × ℝ} {V : I → Jet Room} {ε : I → ℝ}

def weighted (G : Input C2) (h : Jet Room) (t : ℝ) : Form Room :=
  t • ricciForm frame (G.shift.split (G.base+h)) (G.inv h)

theorem weighted_apply (G : Input C2) (h : Jet Room) (t : ℝ) (x y : Room) :
    weighted G h t x y = t * part G h x y := by
  simp only [weighted,smul_apply,smul_eq_mul,part]
  rfl

theorem integral (G : Input C2) (h : Jet Room) (t : ℝ) :
    (∑ i, ∑ j, weighted G h t (G.inv h (frame.l i)) (G.inv h (frame.l j)) *
      weighted G h t (frame.e i) (frame.e j)) = t^2 * energy G h := by
  simp only [weighted_apply,energy,Fluid.norm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold part
  ring

namespace Control
variable (u₀ : Control f M P ε V e h)
include u₀

omit [FiniteDimensional ℝ D] in
theorem inv_limit :
    Tendsto (fun i => (M.input (P i)).inv (ε i • V i)) f (𝓝 ((M.input (e,0)).inv 0)) := by
  let A (i : I) := ((P i,V i),ε i)
  have t : Tendsto A f (𝓝 (((e,0),h),0)) :=
    (u₀.location.prodMk_nhds u₀.jet).prodMk_nhds u₀.scale
  have d := (inverse_smooth (h:=h) u₀.ready).continuousAt.tendsto.comp t
  simpa only [Function.comp_def,A,point,inset,zero_smul] using d

theorem estimate :
    ∃ v, Tendsto (fun i => ((ε i)⁻¹)^2 * energy (M.input (P i)) (ε i • V i))
      f (𝓝 v) := by
  let F i := weighted (M.input (P i)) (ε i • V i) (ε i)⁻¹
  have d : ∀ x y, ∃ v, Tendsto (fun i => F i x y) f (𝓝 v) := by
    intro x y
    simpa only [F,weighted_apply] using u₀.grows x y
  obtain ⟨v,r⟩ := contraction d u₀.inv_limit
  exact ⟨v,r.congr (fun i => integral _ _ _)⟩

end Control

end Ricci5.Flux
