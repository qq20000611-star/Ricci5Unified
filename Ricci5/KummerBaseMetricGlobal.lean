import Ricci5.KummerBaseMetricGood

/-! # Assembly of the global frozen product metric -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BaseMetric

open ProductAtlas Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open Kummer.Residual (Form Space)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
variable {M : Mark.Tensor} {v w : Spin} {x y : E} 
  {S T α t : ℝ} {z : Y}

variable [FlatShape] {p q : FiveManifold} {a b : Site}

open Collar (Fits)
open ProductAtlas.Site

def localBase (S : ℝ) (v : Spin) (a : Site) (x : C2) :=
  stack (Collar.vertical S v a.index x)

def frozen (s : Fits S) (v : Spin) (p : FiveManifold) : Fibre :=
  let a := (exists_good s p).choose
  (a.pick p).symm (localBase S v a (a.plane p.1))

theorem base_convert (s : Fits S) (h : Mark.Band v) (m : Good S a p) (n : Good S b p) :
    assign (a.jac b p) (localBase S v b (b.plane p.1)) = localBase S v a (a.plane p.1) := by
  have l := across s h m n
  funext c
  rw [←key_of c,assign_key]
  change value (stack _) _ _ = stack _ (key c.val.1 c.val.2)
  rw [←value_e (stack (Collar.vertical S v a.index (a.plane p.1))) c.val.1 c.val.2,value_stack (Collar.vertical_sym _ _ _ _),
    value_stack (Collar.vertical_sym _ _ _ _),split_jac m.1 n.1,split_jac m.1 n.1]
  simp only [height,lateral,flat.symm_apply_apply,l.leaf]

theorem read_frozen (s : Fits S) (h : Mark.Band v) (m : Good S a p) :
    a.pick p (frozen s v p) = localBase S v a (a.plane p.1) := by
  let b := (exists_good s p).choose
  have n : Good S b p := (exists_good s p).choose_spec
  unfold frozen
  dsimp only
  rw [pick_convert m.1 n.1]
  exact base_convert s h m n

theorem frozen_pos (s : Fits S) (h : Mark.Band v) (m : p ∈ a.chart.source) :
    Definite (a.pick p (frozen s v p)) := by
  obtain ⟨b,n⟩ := exists_good s p
  rw [←(b.pick p).symm_apply_apply (frozen s v p),pick_convert m n.1,read_frozen s h n]
  exact change_pos (arrow m n.1)
    (stack_pos (Collar.vertical_sym _ _ _ _) (Collar.vertical_pos h _ _ _))

end Ricci5.BaseMetric
