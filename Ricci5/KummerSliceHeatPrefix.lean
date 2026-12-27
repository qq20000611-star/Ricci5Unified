import Ricci5.KummerSliceHeatEncode

/-! # Short-time gain for any family of zero-data jets with a common exponent -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.SliceHeat

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

def factor (α δ : ℝ) := 2*δ + 6*δ^(1-α)

theorem factor_lim (k : Fraction α) : Tendsto (factor α) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have r := sub_pos.mpr k.lt
  simpa only [Real.zero_rpow r.ne',mul_zero,add_zero] using!
    (h.const_mul 2).add ((h.rpow_const (Or.inr r.le)).const_mul 6)

theorem factor_nn (α : ℝ) (h : 0 < δ) : 0 ≤ factor α δ := by unfold factor; positivity

structure Sample (I : Type) (T α : ℝ) where
  U : I → Tower
  B : ℝ
  δ : ℝ
  M : ℝ
  t : ℝ
  range : Range T α δ B
  bounds : Prefix T α δ M U
  earlier : t ∈ Icc 0 T

variable {I : Type}

def samples (I : Type) (T α : ℝ) : Prefixes (Sample I T α) T where
  time u := u.t
  size u := factor α u.δ * (gain u.δ u.t * u.M)
  mem u := u.earlier
  nn u := mul_nonneg (factor_nn α u.range.pos) (mul_nonneg (gain_pos _ _).le u.bounds.1)

theorem Sample.control (u : Sample I T α) :
    Control T α (gain u.δ T*u.M) u.U := u.bounds.2 T (right_mem_Icc.mpr u.range.start)

theorem sample_global (I : Type) (T α : ℝ) (i : I) (w : Word)
    (d : degree w < 2) (e : w ≠ dt) :
    Global (samples I T α) α (fun u => u.U i w) := by
  refine ⟨1,zero_le_one,fun u => ?_⟩
  have a := Prefix.bound u.range u.bounds u.earlier i d.le e
  have b := Prefix.oscillation u.range u.bounds u.earlier i d.le e
  simp only [Parametrix.size,seminorm,d.ne,ite_false] at a b
  simp only [samples,one_mul,factor,add_mul]
  have n := (u.bounds.2 _ u.earlier).nn
  have p := u.range.pos
  constructor
  · exact a.mono ((show 2*(gain u.δ u.t*u.M)*u.δ = 2*u.δ*(gain u.δ u.t*u.M) by ring).trans_le
      (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 6*u.δ^(1-α)) n)))
  exact b.mono ((mul_comm _ _).trans_le (le_add_of_nonneg_left (mul_nonneg (by positivity : 0 ≤ 2*u.δ) n)))

theorem sample_first (I : Type) (T α : ℝ) (i : I) (z : Y) :
    FirstOrder (samples I T α) α (fun u => u.U i []) z := by
  refine ⟨?_,(sample_global I T α i [] (by decide) (by decide)).uniform _,fun j => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y m
    exact fun u => (Tower.smooth u.range.frac (u.control.par i) u.control.nn m).space.differentiableAt
      (by simp)
  apply ((sample_global I T α i [some j] (by simp [cost]) (by simp [dt])).uniform _).congr
  filter_upwards [self_mem_nhdsWithin] with y m
  exact fun u => (Tower.ds_eq u.range.frac (u.control.par i) u.control.nn j (by decide) m).symm

end Ricci5.SliceHeat
