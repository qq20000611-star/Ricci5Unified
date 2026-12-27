import Ricci5.KummerImpulseSmall

/-! # Anchored readings on the larger transverse annuli -/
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

open Microscope (Focus)
open Kummer.Terminal Terminal.Mirror

variable {X : ℕ → E} {q₀ : ℕ → C2}

def rent (W₀ : GroupData (L:=L) e p n) (σ δ θ g₀ R : ℕ → ℝ) (z : Y) (i : ℕ) :=
  R i / mass W₀ σ δ θ z i * g₀ i

structure Shell (W₀ : GroupData (L:=L) e p n) (σ δ θ R : ℕ → ℝ) (z : Y) : Prop where
  pos : ∀ᶠ i in p, 0 < R i
  small : Tendsto R p (𝓝 0)
  short : ∀ᶠ i in p, R i ≤ clock L σ δ θ z i
  large : ∀ᶠ i in p, mass W₀ σ δ θ z i ≤ R i / 2

theorem rent_eq (W₀ : GroupData (L:=L) e p n) (h : 0 < R n₀) (C : ℝ) :
    |rent W₀ σ δ θ g₀ R z n₀ * C / (R n₀/2)| =
      2 * |g₀ n₀ * C / mass W₀ σ δ θ z n₀| := by
  rw [show rent W₀ σ δ θ g₀ R z n₀ * C / (R n₀/2) =
      2*(g₀ n₀ * C / mass W₀ σ δ θ z n₀) by
    unfold rent
    field_simp]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

variable (b₀ : Shell W₀ σ δ θ R z)
include b₀
theorem Shell.distance (h : Tendsto q₀ p (𝓝 q))
    (d : flatNorm q = 1) (i₀ : Tip) :
    ∀ᶠ i in p, R i / 2 ≤ ρ (corner i₀ (R i) (angle (θ i) (δ i) z) (q₀ i)) ∧
      ρ (corner i₀ (R i) (angle (θ i) (δ i) z) (q₀ i)) ≤ 4 * (R i/2) := by
  have j : Continuous flatNorm := by unfold flatNorm; fun_prop
  have g := (j.continuousAt.tendsto.comp h).sqrt
  rw [d,Real.sqrt_one] at g
  have f := b₀.small.mul g
  rw [zero_mul] at f
  filter_upwards [f.eventually (ge_mem_nhds coreRadius_pos),b₀.pos,
    g.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    g.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))] with i t r a b
  rw [norm _ r _ _ t]
  simp only [Function.comp_apply] at a b
  constructor <;> linarith only [mul_le_mul_of_nonneg_left a r.le,mul_le_mul_of_nonneg_left b r.le]

end Ricci5.Rescaling
