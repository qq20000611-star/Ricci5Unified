import Ricci5.KummerRescalingDisplacement

/-! # Comparison of the affine and punctured weights at a regular point of a cap -/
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

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open Reading Panel CapLens
open BaseMetric (height lateral)
open Microscope (atTime angle)
open CapScale (dilate)
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {j : J} {p : Ultrafilter ℕ} {e : 0 ≤ c+1}
    {σ δ g₀ θ R : ℕ → ℝ} {a u r s t κ : ℝ} {q q' : C2} {H : ℕ → E → C2}
    {i₀ : Tip} {d₀ : Bool}

variable {W₀ : GroupData (L:=L) e p n}
variable (m : Anchor W₀ T σ δ θ g₀ z r)

variable {C : ∀ i, Core (W₀.index i)} {n₀ : ℕ} {y : Y}
    {Φ : ℕ → E → E} {A : Stage L} {U : Tensor}

open Outside (Above ρ component)
open Kummer.EHBolt Kummer.Forms

omit [FlatShape] in
theorem outside_weight (e : 0 ≤ c+1) {g A M : ℝ} (u : 0 < a) (k : a ≤ t) (l : a ≤ s)
    (h : s ≤ A*a) (d : 0 < A) (m : |g*t^(c+1)/a| ≤ M) :
    |g * ((t+s)^(c+1)/s)| ≤ M*(1+A)^(c+1) := by
  have x := u.trans_le k
  have y := u.trans_le l
  have z := Real.rpow_pos_of_pos x (c+1)
  have w := Real.rpow_pos_of_pos (add_pos x y) (c+1)
  rw [abs_mul,abs_div,abs_of_pos w,abs_of_pos y,←mul_div_assoc]
  rw [abs_div,abs_of_pos u,abs_mul,abs_of_pos z] at m
  have b := Optics.cost e u.le x (add_pos x y).le y (C₀:=1) (C₁:=1+A) (by linarith)
    (by nlinarith) (by positivity)
  rw [abs_of_nonneg (by positivity),one_mul] at b
  have f : |g| * (t+s)^(c+1)/s = |g| * t^(c+1)/a *
      (a/t^(c+1)*((t+s)^(c+1)/s)) := by field_simp
  rw [f]
  exact mul_le_mul m b (by positivity) ((show 0 ≤ |g| * t^(c+1)/a by positivity).trans m)

include m in
theorem Anchor.minor : ∀ᶠ i in p, mass W₀ σ δ θ z i ≤ clock L σ δ θ z i := by
  have d := ((L.price_zero (d:=1/2) (by norm_num) 1).comp W₀.small).const_mul 2
  rw [mul_zero] at d
  filter_upwards [m.timed.center,d.eventually (ge_mem_nhds zero_lt_one)] with i a t
  let f : Microscope.Focus (W₀.index i) := ⟨_,angle (θ i) (δ i) z,a⟩
  exact f.mass_root.trans ((div_le_one f.long).mp (f.root_bound.trans t) |>.trans f.less)

theorem distance (h : Profile p z.2 H q) (e : 1 < flatNorm q) (i₀ : Tip) (u : Tendsto R p (𝓝 0))
    (w : ∀ᶠ i in p, 0 < R i) (θ δ : ℕ → ℝ) :
    ∃ A > 0, ∀ᶠ i in p, R i ≤ ρ (centerAt i₀ R θ δ H z i) ∧
      ρ (centerAt i₀ R θ δ H z i) ≤ A * R i := by
  have j : Continuous flatNorm := by unfold flatNorm; fun_prop
  have d := (j.continuousAt.tendsto.comp h.at_center).sqrt
  have k := u.mul d
  rw [zero_mul] at k
  have a : 1 < Real.sqrt (flatNorm q) := (Real.lt_sqrt zero_le_one).mpr (by simpa)
  refine ⟨_,zero_lt_one.trans (a.trans (lt_add_one _)),?_⟩
  filter_upwards [k.eventually (ge_mem_nhds coreRadius_pos),w,d.eventually (le_mem_nhds a),
    d.eventually (ge_mem_nhds (lt_add_one _))] with i m r f g
  rw [centerAt,norm _ r _ _ m]
  exact ⟨le_mul_of_one_le_right r.le f,(mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right g r.le)⟩

end Ricci5.Rescaling
