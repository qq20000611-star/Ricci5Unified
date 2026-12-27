import Ricci5.KummerA3Interpolation
import Ricci5.CapBoundedIncrements

/-! # Second differences and stationarity without differentiating the heat equation -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open MeasureTheory CapHeat
open Ricci5.CapMoments
namespace Core
variable {N : Type*} [MeasurableSpace N]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MetricSpace N]
variable {a : End N} {T t c : ℝ}
variable {M : Operator a E}

namespace PointHeat
variable {σ C : ℝ}


structure Estimates (u : PointHeat M c T) (σ C : ℝ) : Prop where
  exponent : 0<σ
  constant : 0≤C
  dt : Decay a T σ C u.time
  dzz : Decay a T σ C u.axial₂

variable {u : PointHeat M c T} {h : ℝ}

theorem Estimates.back (p : Estimates u σ C) (l : 0≤h) :
    Estimates (u.sub (u.back l)) σ (2*C) :=
  ⟨p.exponent,mul_nonneg (by norm_num) p.constant,
    decay_sub p.dt (g:=(u.back l).time) (fun t ht => p.dt (t-h) ((sub_le_self _ l).trans ht)),
    decay_sub p.dzz (g:=(u.back l).axial₂) (fun t ht => p.dzz (t-h) ((sub_le_self _ l).trans ht))⟩

theorem Estimates.diff (p : Estimates u σ C) (h : ℝ) :
    Estimates (u.diff h) σ (2*C) :=
  ⟨p.exponent,mul_nonneg (by norm_num) p.constant,
    decay_sub (f:=(u.shift h).time) (fun t ht z => p.dt t ht (z+h)) p.dt,
    decay_sub (f:=(u.shift h).axial₂) (fun t ht z => p.dzz t ht (z+h)) p.dzz⟩

theorem Estimates.decay_back (p : Estimates u σ C) (l : 0≤h) :
    Decay a T σ (C*h) (u.sub (u.back l)).val := by
  intro t ht z x
  have b := (convex_Iic T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun s => u.val s z x) (f':=fun s => u.time s z x)
    (fun s hs => u.dt s hs z x) (fun s hs => p.dt s hs z x)
    (mem_Iic.mpr ((sub_le_self t l).trans ht)) (mem_Iic.mpr ht)
  rw [sub_sub_cancel,Real.norm_eq_abs,abs_of_nonneg l] at b
  apply b.trans
  unfold envelope
  exact le_of_eq (by ring)

theorem Estimates.decay_diff (p : Estimates u σ C) (h : ℝ) :
    Decay a T σ (C*‖h‖*‖h‖) ((u.diff h).diff h).val := by
  intro t ht z x
  have m := axial_diff_bound (f:=fun y => u.val t y x) (g:=fun y => u.axial t y x)
    (k:=fun y => u.axial₂ t y x) (fun y => u.dz t ht y x)
    (fun y => u.dzz t ht y x) (fun y => p.dzz t ht y x) z h
  apply m.trans
  unfold envelope
  exact le_of_eq (by ring)

variable [BorelSpace N] [SecondCountableTopology N] [a.μ.IsOpenPosMeasure]

theorem Estimates.rigid (p : Estimates u σ C) (hc : 0<c)
    {A : ℝ} (hA : 0≤A) (b : Decay a T σ A u.val) (ht : t≤T) (z y : ℝ) :
    u.val t z=u.val T y :=
  (u.power p.exponent hA p.constant p.constant b p.dt p.dzz).rigid hc ht z y

theorem Estimates.time_increment (p : Estimates u σ C) (hc : 0<c)
    (l : 0≤h) (ht : t≤T) (z : ℝ) (x : N) :
    u.val t z x-u.val (t-h) z x=u.val T z x-u.val (T-h) z x :=
  congrFun ((p.back l).rigid hc (mul_nonneg p.constant l) (p.decay_back l) ht z z) x

theorem Estimates.space_increment (p : Estimates u σ C) (hc : 0<c)
    (h z : ℝ) (x : N) :
    u.val T (z+h+h) x-u.val T (z+h) x-(u.val T (z+h) x-u.val T z x)=
      u.val T (h+h) x-u.val T h x-(u.val T h x-u.val T 0 x) := by
  have e := congrFun (((p.diff h).diff h).rigid hc
    (mul_nonneg (mul_nonneg p.constant (norm_nonneg h)) (norm_nonneg h))
    (p.decay_diff h) le_rfl z 0) x
  change u.val T (z+h+h) x-u.val T (z+h) x-(u.val T (z+h) x-u.val T z x)=
    u.val T (0+h+h) x-u.val T (0+h) x-(u.val T (0+h) x-u.val T 0 x) at e
  rwa [zero_add] at e

def Bounded (u : PointHeat M c T) : Prop :=
  ∀ x, ∃ M, ∀ t≤T, ∀ z, ‖u.val t z x‖≤M

theorem Estimates.constant_time (p : Estimates u σ C) (hc : 0<c) (b : u.Bounded)
    (ht : t≤T) (z : ℝ) : u.val t z=u.val T z := by
  funext x
  obtain ⟨M,m⟩ := b x
  apply backward_constant (f:=fun r => u.val r z x) (fun s hs => m s hs z) _ ht
  exact fun _ l _ hs => p.time_increment hc l hs z x

theorem Estimates.constant_axial (p : Estimates u σ C) (hc : 0<c) (b : u.Bounded)
    (z : ℝ) : u.val T z=u.val T 0 := by
  funext x
  obtain ⟨M,m⟩ := b x
  apply second_constant (f:=fun y => u.val T y x) (m T le_rfl) _ z
  exact fun h y => p.space_increment hc h y x

theorem Estimates.constant_value (p : Estimates u σ C) (hc : 0<c) (b : u.Bounded)
    (ht : t≤T) (z y : ℝ) : u.val t z=u.val T y := by
  rw [p.constant_time hc b ht z,p.constant_axial hc b z,p.constant_axial hc b y]

theorem Estimates.time_zero (p : Estimates u σ C) (hc : 0<c) (b : u.Bounded)
    (ht : t≤T) (z : ℝ) : u.time t z=0 := by
  funext x
  have k : HasDerivWithinAt (fun s => u.val s z x) 0 (Iic T) t :=
    (hasDerivAt_const t (u.val T z x)).hasDerivWithinAt.congr_of_mem
      (fun s m => congrFun (p.constant_time hc b m z) x) ht
  have r := uniqueDiffOn_Iic T t ht
  exact ((u.dt t ht z x).derivWithin r).symm.trans (k.derivWithin r)

theorem Estimates.axial_zero (p : Estimates u σ C) (hc : 0<c) (b : u.Bounded)
    (ht : t≤T) (z : ℝ) : u.axial t z=0 := by
  have h : u.val t = fun _ => u.val T 0 := funext fun y => p.constant_value hc b ht y 0
  funext x
  have k := (u.dz t ht z x).deriv
  rw [h,deriv_const] at k
  exact k.symm

theorem Estimates.axial₂_zero (p : Estimates u σ C) (hc : 0<c) (b : u.Bounded)
    (ht : t≤T) (z : ℝ) : u.axial₂ t z=0 := by
  have h : u.axial t = fun _ => 0 := funext fun y => p.axial_zero hc b ht y
  funext x
  have k := (u.dzz t ht z x).deriv
  rw [h,deriv_const] at k
  exact k.symm

end PointHeat

end Core
end Ricci5.Kummer.MovingCap
