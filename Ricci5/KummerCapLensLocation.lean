import Ricci5.KummerCapLensDomain

/-! # Centers, observation scales and angular lifts of the core charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLens

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix Upgrade
open CapRead (realPoint site place entry)
open BaseMetric (lateral height)
variable [FlatShape] {b : Tip} {d : Bool} {p q : C2} {U W : Tensor}
  {x : E} {z : Y} {a : Arc} {r s t T α : ℝ}

open Cylinder
variable {D : E →L[ℝ] E} {V H : J → Field} {B : E ≃L[ℝ] E}

open Reading Panel AxialFamily
open Lens (zoom inspectAll)
open Outside (duration duration_pos)
open Metric
variable {L : Main.Setup} {i : Stage L} {c u v w : ℝ}

def center (r : ℝ) (p : C2) (u : ℝ) := flat (r • p,u)

omit [FlatShape] in
theorem location (e : 0 < r) (p : C2) (u v : ℝ) (x : E) :
    frame r (center r p u + (v*r) • x) =
      flat (CapScale.dilate r (p + v • lateral x),u+v*r*height x) := by
  have l : (v*r) • x = flat (r • v • lateral x,v*r*height x) := by
    conv => lhs; arg 2; rw [←BaseMetric.split x]
    rw [←map_smul,Prod.smul_mk,smul_smul,mul_comm r v,smul_eq_mul]
  rw [l,center,←map_add,Prod.mk_add_mk,←smul_add,frame_at e]

theorem valid (L : Main.Setup) (e : 0 < r) (k : 256*r ≤ patch) (h : ‖p‖ ≤ 4)
    (l : ‖x‖ ≤ 2) (u : ℝ) :
    lateral (frame r (center r p u + (shrink L*r) • x)) ∈ affineDomain := by
  rw [location e]
  simp only [lateral,flat.symm_apply_apply]
  exact inner e k (moved L h l)

theorem duration_bound (L : Main.Setup) (e : 0 < r) (k : 256*r ≤ patch) :
    (shrink L*r)^2 ≤ duration L/16 := by
  have h : shrink L * Outer.physical.R ≤ Real.sqrt (duration L/16) :=
    (le_div_iff₀ (zero_lt_one.trans_le Outer.physical.size)).mp (min_le_right _ _)
  have f := (mul_le_mul_of_nonneg_left ((tiny k).le.trans Outer.physical.size)
    (shrink_pos L).le).trans h
  have v := pow_le_pow_left₀ (mul_nonneg (shrink_pos L).le e.le) f 2
  rw [Real.sq_sqrt (div_nonneg (duration_pos L).le (by norm_num))] at v
  exact v

structure Core (i : Stage L) where
  t : ℝ
  u : ℝ
  b : Tip
  d : Bool
  p : C2
  time : t ∈ Icc 0 i.T
  angle : u ∈ Icc (-Real.pi) Real.pi
  bound : ‖p‖ ≤ 4

end Ricci5.CapLens
