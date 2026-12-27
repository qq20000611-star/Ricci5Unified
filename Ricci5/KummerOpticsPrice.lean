import Ricci5.KummerOpticsExterior

/-! # Comparison of time scales and of exterior weights under displacement -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Optics

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Cylinder Upgrade Weighted
variable {I : Type*} {l : Filter I} {α M t T r R : ℝ} {x : E} {z y : Y}
  {f g : I → Field} {F : Field} {b : Bool}

open Kummer Kummer.Main Panel Reading CapLens ProductAtlas
open Stage (Scope Series)
open Kummer.CanonicalForm Kummer.CapMetric
open ALE (Spin)
variable [FlatShape] {L : Setup} {a : Stage L} {c : ℝ} {j : J} {n : ℕ}
    {U W : Tensor} {p : Ultrafilter ℕ} {B : ℕ → Stage L}
    {P : ∀ i, Probe (B i)} {C : ∀ i, Core (B i)}
    {A : ∀ i, RingAt (B i)} {e : 0 ≤ c+1}

open Outside (ρ component project duration)
open Lens (zoom)
open Microscope (atTime Focus)
variable (w : GroupData (L:=L) e p n)
variable {σ δ g₀ : ℕ → ℝ} {X : ℕ → E} {s C₀ C₁ : ℝ}

open Kummer.Terminal Terminal.Mirror
variable {v u d : ℝ}

theorem enlarge_size (a₀ a₁ : Focus a) (h : Close a₀.pin a₁.pin r) :
    a₁.size ≤ a₀.size + 2*r := by
  obtain ⟨b,m⟩ := (a₀.close a₁).mp h
  have d := (q_lip L.z a₁.u a₀.u).trans b
  have g := abs_le.mp m
  have k : |q L.z a₀.u| ≤ a₀.size := by
    apply le_of_sq_le_sq _ a₀.pos.le
    rw [sq_abs,a₀.base_sq]
    linarith [a₀.active.2]
  have n := pow_le_pow_left₀ (abs_nonneg _) ((abs_sub_abs_le_abs_sub _ _).trans d
    |> sub_le_iff_le_add.mp) 2
  rw [sq_abs] at n
  apply le_of_sq_le_sq _ (add_nonneg a₀.pos.le (mul_nonneg (by norm_num) h.nn))
  rw [a₁.base_sq]
  nlinarith [a₀.base_sq,mul_le_mul_of_nonneg_left k h.nn,mul_nonneg a₀.pos.le h.nn,
    sq_abs (q L.z a₀.u),g.1]

omit [FlatShape] in
theorem cost (e : 0 ≤ c+1) (p : 0 ≤ u) (q : 0 < v) (a : 0 ≤ r)
    (b : 0 < s) (h : u ≤ C₀*s) (k : r ≤ C₁*v) (j : 0 ≤ C₁) :
    |(u/v^(c+1)) * (r^(c+1)/s)| ≤ C₀ * C₁^(c+1) := by
  have z := Real.rpow_nonneg a (c+1)
  have y := Real.rpow_pos_of_pos q (c+1)
  rw [abs_of_nonneg (by positivity),show u/v^(c+1)*(r^(c+1)/s) =
    u/s * (r^(c+1)/v^(c+1)) by ring]
  refine mul_le_mul ((div_le_iff₀ b).mpr h) ((div_le_iff₀ y).mpr ?_) (by positivity)
    ((div_nonneg p b.le).trans ((div_le_iff₀ b).mpr h))
  rw [←Real.mul_rpow j q.le]
  exact Real.rpow_le_rpow a k e

theorem outer_cost (e : 0 ≤ c+1) (p : 0 ≤ u) (q : 0 < v)
    (b : 0 < ρ x) (h : u ≤ C₀ * ρ x) (k : reach L t x ≤ C₁*v) (j : 0 ≤ C₁) :
    |(u/v^(c+1)) * weight L c t x| ≤ C₀ * C₁^(c+1) :=
  cost e p q (reach_pos _ _ b).le b h k j

end Ricci5.Optics
