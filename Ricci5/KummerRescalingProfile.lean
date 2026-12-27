import Ricci5.KummerReframeOutside

/-! # Smooth spatial families with convergent finite parameters -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Rescaling

open Kummer.AxisHeat ProductAtlas AtlasHeat Parametrix Cylinder Upgrade Optics
variable {I : Type*} {l : Filter I} {T α : ℝ} {x : E} {z : Y} {b : Bool}
variable {P V W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : I → E → V} {G : I → E → W} {v : V} {w : W} {d : I → V} {k : V → W}

inductive Profile (l : Filter I) (x : E) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (I → E → V) → V → Prop
  | mk {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {a : I → P} {q : P} (φ : P → E → V) (e : Tendsto a l (𝓝 q))
      (h : ContDiffAt ℝ ∞ (Function.uncurry φ) (q,x)) :
      Profile l x (fun i => φ (a i)) (φ q x)

namespace Profile

theorem const (x : E) (e : Tendsto d l (𝓝 v)) :
    Profile l x (fun i _ => d i) v :=
  .mk (fun a _ => a) e contDiffAt_fst

theorem fixed (l : Filter I) (x : E) : Profile l x (fun _ y => y) x :=
  .mk (fun (_ : ℝ) y => y) (tendsto_const_nhds (x:=0)) contDiffAt_snd

theorem at_center (h : Profile l x F v) : Tendsto (fun n => F n x) l (𝓝 v) := by
  cases h with
  | mk φ e m => exact m.continuousAt.tendsto.comp (e.prodMk_nhds tendsto_const_nhds)

theorem jointly (h : Profile l z.2 F v) (T : ℝ) :
    Tendsto (fun y : I × Y => F y.1 y.2.2) (joint l T z) (𝓝 v) := by
  cases h with
  | mk φ e m => exact m.continuousAt.tendsto.comp (Lens.tracked T z e)

theorem comp (h : Profile l x F v) (m : ContDiffAt ℝ ∞ k v) :
    Profile l x (fun i y => k (F i y)) (k v) := by
  cases h with
  | mk φ e a => exact .mk (fun q y => k (φ q y)) e (m.comp (f:=Function.uncurry φ) _ a)

theorem prod (h : Profile l x F v) (m : Profile l x G w) :
    Profile l x (fun i y => (F i y,G i y)) (v,w) := by
  cases h with
  | @mk A _ _ a q φ e h =>
    cases m with
    | @mk B _ _ c r ψ u m =>
      refine .mk (fun p : A × B => fun y => (φ p.1 y,ψ p.2 y)) (e.prodMk_nhds u) ?_
      exact (h.comp (f:=fun j : (A × B) × E => (j.1.1,j.2)) ((q,r),x) (by fun_prop)).prodMk
        (m.comp (f:=fun j : (A × B) × E => (j.1.2,j.2)) ((q,r),x) (by fun_prop))

end Profile

end Ricci5.Rescaling
