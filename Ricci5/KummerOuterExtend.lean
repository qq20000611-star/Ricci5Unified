import Ricci5.KummerOuterJets
import Ricci5.KummerA2Pairs

/-! # Independence of the regularized jets on the whole closed half-space -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

theorem extend_space {G' H' : Field} (u : Along (some 1) G G') (v : Along (some 1) H H')
    (h : ∀ z : Y, z.1 < T → 0 < radius 0 z → G z = H z)
    (z : Y) (a : z.1 < T) : G z = H z := by
  by_cases p : 0 < radius 0 z
  · exact h z a p
  have e : off z.2 = 0 := by
    simpa [radius] using le_antisymm (not_lt.mp p) (radius_nonneg 0 z)
  have j : z.2 1 = 0 := congrArg (fun v : N => v 0) e
  have l := (u.spatial z.1 z.2).continuousAt.continuousWithinAt (s:=Ioi 0)
  have r := (v.spatial z.1 z.2).continuousAt.continuousWithinAt (s:=Ioi 0)
  have b : ∀ᶠ t in 𝓝[>] (0:ℝ), G (z.1,z.2+t • Kummer.AxisHeat.e 1) = H (z.1,z.2+t • Kummer.AxisHeat.e 1) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply h (z.1,z.2+t • Kummer.AxisHeat.e 1) a
    apply keep_pos (j:=0)
    have q : t ≠ 0 := ne_of_gt ht
    simp [keep,Kummer.AxisHeat.e,j,q]
  have w := tendsto_nhds_unique (l.tendsto.congr' b) r.tendsto
  simpa using w

theorem extend_time {G' H' : Field} (u : Along none G G') (v : Along none H H')
    (h : ∀ z : Y, z.1 < T → G z = H z) (z : Y) (a : z.1 ≤ T) : G z = H z := by
  have l := (u.temporal z.2 z.1).continuousAt.continuousWithinAt (s:=Iio z.1)
  have r := (v.temporal z.2 z.1).continuousAt.continuousWithinAt (s:=Iio z.1)
  have b : ∀ᶠ t in 𝓝[<] z.1, G (t,z.2) = H (t,z.2) :=
    (show ∀ᶠ t in 𝓝[<] z.1, t < z.1 from self_mem_nhdsWithin).mono fun t u => h (t,z.2) (lt_of_lt_of_le u a)
  exact tendsto_nhds_unique (l.tendsto.congr' b) r.tendsto

theorem agreement (u : Coherent U) (v : Coherent V)
    (h : ∀ z : Y, z.1 < T → 0 < radius 0 z → U [] z = V [] z)
    (w : Word) (z : Y) (a : z.1 ≤ T) : U w z = V w z :=
  extend_time (u none w) (v none w)
    (extend_space (u (some 1) w) (v (some 1) w) (match_jet u v h w)) z a

theorem Ancient.agreement (r : Ancient T F) (p : 0 < b) (q : 0 < c) (w : Word)
    (a : z.1 ≤ T) : lift b F w z = lift c F w z := by
  apply Outer.agreement (lift_along p r.order) (lift_along q r.order) _ _ _ a
  intro y j k
  rw [lift_value,lift_value,r.identity j k p,r.identity j k q]

end Ricci5.Outer
