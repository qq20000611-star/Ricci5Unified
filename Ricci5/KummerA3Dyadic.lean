import Ricci5.KummerA3Shells

/-! # Scale bookkeeping for the full multiplier, for any number of modes -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap

open Ricci5.CapMoments MeasureTheory Ricci5.PeriodMoments
variable {U E : Type*} [MeasurableSpace U] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α σ K ε F W : ℝ} {S : Set AxialPoint} {f : AxialPoint → ℝ}

/-- The slow and cutoff ratios at a given axial centre. The defect
sequence is a² b⁴ d_b. No rate of convergence, power law, global
pointwise control of d_b or specific choice of p is required. -/
structure Weights (σ : ℝ) where
  slow : ℝ
  edge : ℝ
  slow_range : slow ∈ Icc (0:ℝ) 1
  edge_pos : 0 < edge
  d : ℕ → ℝ
  nn : ∀ j, 0 ≤ d j
  geo : ℝ
  sum : HasSum (fun j => d j * ratio σ ^ j) geo

/-- Write the integrals in core units. The source has been multiplied by
a²/A. The section and its scaled first derivative a w_z are divided by A.
A shell b = a 2^j has (a/b)^σ = ratio σ ^ j. The edge may be taken
as one annulus of size R_in. -/
structure Row (U E : Type*) [MeasurableSpace U] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Set AxialPoint) (α σ K F W : ℝ)
    (f : AxialPoint → ℝ) where
  scale : Weights σ
  source : AxialPoint → ℝ
  time : AxialPoint → ℝ
  axial : AxialPoint → ℝ
  defect : AxialPoint → ℝ
  cutoff : AxialPoint → ℝ
  values : ∀ x ∈ S, f x = source x + time x + axial x + defect x + cutoff x
  data : Expansion U E S α K (fun _ => 1) (fun j => ratio σ^j * F) source
  evolution : Expansion U E S α K (fun _ => scale.slow^2) (fun j => ratio σ^j * W) time
  mixed : Expansion U E S α K (fun _ => scale.slow) (fun j => ratio σ^j * W) axial
  geometry : Expansion U E S α K scale.d (fun j => ratio σ^j * W) defect
  boundary : Piece (U:=U) (E:=E) S α K (scale.edge^2) (scale.edge^σ * W) cutoff

def cost (K σ : ℝ) := 2*K^3*(2*(1-ratio σ)⁻¹)

theorem cost_nn (K : ℝ) (hk : 0 ≤ K) (hs : 0 < σ) : 0 ≤ cost K σ := by
  have := sub_pos.mpr (ratio_lt_one hs)
  unfold cost
  positivity

theorem Row.bound (r : Row U E S α σ K F W f)
    (error : r.scale.slow + r.scale.edge^(σ+2) + r.scale.geo ≤ ε)
    (hs : 0 < σ) (hk : 0 ≤ K) (hf : 0 ≤ F) (hw : 0 ≤ W) :
    BoxBound S α f (cost K σ * (F + ε*W)) := by
  let z := r.scale
  have l := z.slow_range.1
  have d := z.edge_pos
  have b := ratio_pos σ
  have a := ratio_lt_one hs
  let H := (1-ratio σ)⁻¹
  have t : 1 ≤ H := (one_le_inv₀ (sub_pos.mpr a)).mpr (sub_le_self _ b.le)
  have p : 0 < H := one_pos.trans_le t
  have g : HasSum (fun j : ℕ => ratio σ^j) H := hasSum_geometric_of_lt_one b.le a
  have j := r.data.bound hk (fun _ => zero_le_one) (fun _ => by positivity)
    ((g.mul_right F).mul_left 1)
  have i := r.evolution.bound hk (fun _ => sq_nonneg _) (fun _ => by positivity)
    ((g.mul_right W).mul_left (z.slow^2))
  have k := r.mixed.bound hk (fun _ => l) (fun _ => by positivity) ((g.mul_right W).mul_left z.slow)
  have m := r.geometry.bound hk z.nn (fun _ => by positivity) (D:=z.geo*W) (by
    simpa only [mul_assoc] using z.sum.mul_right W)
  have e := r.boundary.bound hk (sq_nonneg _) (mul_nonneg (Real.rpow_pos_of_pos d _).le hw)
  have ge : 0 ≤ z.geo := by
    rw [← z.sum.tsum_eq]; exact tsum_nonneg fun j => mul_nonneg (z.nn j) (pow_nonneg b.le _)
  have pk : 0 ≤ z.edge^(σ+2) := by positivity
  have total : (1*(H*F) + z.slow^2*(H*W) + z.slow*(H*W) + z.geo*W +
      z.edge^2*(z.edge^σ*W)) ≤ 2*H*(F+ε*W) := by
    rw [← mul_assoc (z.edge^2),mul_comm (z.edge^2),← Real.rpow_add_natCast d.ne']
    norm_num
    have m₁ := mul_le_mul_of_nonneg_right
      (show z.slow^2 ≤ z.slow by nlinarith [z.slow_range.2]) (mul_nonneg p.le hw)
    have m₂ := mul_le_mul_of_nonneg_right error (show 0 ≤ 2*H*W by positivity)
    have m₃ := mul_le_mul_of_nonneg_right (show 1 ≤ 2*H by linarith)
      (mul_nonneg (add_nonneg pk ge) hw)
    linarith only [m₁,m₂,m₃,mul_nonneg p.le hf]
  let q := (((j.add i).add k).add m).add e
  have v := q.mono (C:=cost K σ * (F + ε*W)) (by
    unfold cost
    change 2*K^3*(1*(H*F)) + 2*K^3*(z.slow^2*(H*W)) +
      2*K^3*(z.slow*(H*W)) + 2*K^3*(z.geo*W) + 2*K^3*(z.edge^2*(z.edge^σ*W)) ≤ _
    simp only [← mul_add, mul_assoc (2*K^3)]
    exact mul_le_mul_of_nonneg_left total (by positivity))
  constructor
  · intro x hx
    rw [r.values x hx]
    exact v.size x hx
  intro x hx y hy
  rw [r.values x hx,r.values y hy]
  exact v.diff x hx y hy
end Ricci5.Kummer.MovingCap
