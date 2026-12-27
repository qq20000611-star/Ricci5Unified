import Ricci5.KummerCoveringCut

/-! # The stationary limit on the ordinary flat cover -/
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

open Pencil (Stroke Sheet)
open Canvas (Room)

theorem flat_back (k : 0 < flatNorm x) (v : Spin) :
    (base 0).back (stop v) x = Shelter.plain.back (stop v) x := by
  have i : Continuous (fun p : Room => flatNorm p.2) := by unfold flatNorm; fun_prop
  have e : (base 0).ambient (stop v) =ᶠ[𝓝 (0,x)] Shelter.plain.ambient (stop v) := by
    filter_upwards [(i.tendsto (0,x)).eventually (lt_mem_nhds k)] with y l
    simp only [Sheet.ambient,Pencil.along,Sheet.product,base,Shelter.plain,zero_mul,
      Twisted.cone_zero l]
  exact Prod.ext e.eq_of_nhds (Prod.ext e.fderiv_eq e.fderiv.fderiv_eq)

omit [FlatShape] in
theorem rest_congr {H K : Sheet C2} (e : H.back (stop v) x = K.back (stop v) x)
    (F : Spin × C2 → ℝ) :
    price H F (stop v) x 0 = price K F (stop v) x 0 := by
  have h := (Still.silent H x (u:=stop v) rfl).1
  have k := (Still.silent K x (u:=stop v) rfl).1
  simp only [price,cost,Weld.State.speed,Weld.realize,Pencil.Input.shift,Pencil.Input.inv,
    Pencil.Input.motion,Pencil.Input.base,Pencil.Input.ref,Sheet.input,Still.shear,h,k,e]

omit [FlatShape] in
theorem shell_flat (v : Spin) (x : C2) : shellRadius 0 (v,x) = Barrier.root (flatNorm x^2) := by
  simp [shellRadius]

theorem ticks_zero (k : 0 < flatNorm x) (u : Stroke) :
    Pencil.ticks (shellRadius 0) u x = 0 := by
  have d := Pencil.rate (u:=u) ((shell_regular (b:=0) k u.value).differentiableAt (by simp))
  simp only [shell_flat] at d
  exact d.unique (hasDerivAt_const _ _)

theorem data_zero (k : 0 < flatNorm x) (u w : Stroke) :
    Pencil.data (shellRadius 0) u x = Pencil.data (shellRadius 0) w x := by
  have d : Pencil.along (shellRadius 0) u = Pencil.along (shellRadius 0) w := by
    funext p
    rw [Pencil.along,Pencil.along,shell_flat,shell_flat]
  simp only [Pencil.data,Pencil.value,Pencil.first,Pencil.second,shell_flat,d,ticks_zero k]

theorem flat_drop (h : Mark.Band v) (l : magnitude v = (1:ℝ)^2)
    (k : 0 < flatNorm x) (u : Stroke) :
    shellRadius 0 (u.value,x) * price (Bearing.sheet 0 0) (capped 0 0) u x 0 ≤ -3 := by
  have e := base_drop h l k (b:=0) le_rfl
  rw [rest_congr (flat_back k v),shell_flat] at e
  rw [shell_flat,Bearing.at_zero,capped_zero,price,Portal.plain_input u (stop v) x x,
    data_zero k u (stop v)]
  exact e

end Ricci5.Covering
