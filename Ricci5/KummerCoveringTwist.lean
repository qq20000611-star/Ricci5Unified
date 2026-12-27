import Ricci5.KummerCoveringBase
import Ricci5.KummerCoveringConvergence

/-! # The sign persists at zero area and under the normalized twists -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm Kummer.CapMetric
open Kummer.PeriodFrame
open ALE (Spin)
open AxialFamily (patch fits)
variable {v w : Spin} {x y : C2} {r s : ℝ}
open Still (stop)
open Shelter (base modelAt)
variable [FlatShape] {d : Bool} {b η : ℝ}

theorem base_drop (h : Mark.Band v) (l : magnitude v = (1:ℝ)^2)
    (k : 0 < flatNorm x) (p : 0 ≤ b) :
    shellRadius b (v,x) * price (base b) (shellRadius b) (stop v) x 0 ≤ -3 := by
  rcases p.eq_or_lt with e|j
  · subst b
    have i : Tendsto (fun b => shellRadius b (v,x)) (𝓝[>] (0:ℝ))
        (𝓝 (shellRadius 0 (v,x))) :=
      (shell_smooth (b:=0) k v).continuousAt.tendsto.comp
        ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds
          tendsto_const_nhds)
    have m : Tendsto (fun b => price (base b) (shellRadius b) (stop v) x 0)
        (𝓝[>] (0:ℝ)) (𝓝 (price (base 0) (shellRadius 0) (stop v) x 0)) :=
      price_tendsto (J:=base) (W:=shellRadius) (u:=stop v) (θ:=fun b => b)
        (a:=0) (x:=x) (U':=fun _ => stop v) (X':=fun _ => x) (M':=fun _ => 0)
        (Shelter.moving h k _) (Shelter.sound h k _) (shell_smooth k v)
        nhdsWithin_le_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    apply le_of_tendsto (i.mul m)
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact positive_drop h l k hc
  exact positive_drop h l k j

theorem twisted_drop (h : Mark.Band v) (l : magnitude v = (1:ℝ)^2)
    (k : 0 < flatNorm x) (p : 0 ≤ b) (η : ℝ) :
    shellRadius b (v,x) * price (modelAt η b) (shellRadius b) (stop v) x 0 ≤ -3 :=
  model_drop h k (fun _ i => base_drop h l i p) η

end Ricci5.Covering
