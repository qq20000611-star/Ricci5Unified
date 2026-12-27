import Ricci5.KummerRescalingSmall

/-! # Normalized lifts into an exterior chart with zero tangential offset -/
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

def corner (b : Tip) (r u : ℝ) (q : C2) := ProductLattice.join 0
  (wrap_surjective (halfPeriod b)).choose + flat (r • q,u)

theorem above (b : Tip) (r u : ℝ) (q : C2) :
    Above (corner b r u q) b (r • q) := by
  unfold Above corner
  rw [Outside.foot_add,Outside.foot_flat,Outside.foot,ProductLattice.tail_join,
    (wrap_surjective _).choose_spec]

theorem axis (b : Tip) (r u : ℝ) (q : C2) : corner b r u q 0 = u := by
  rw [corner,PiLp.add_apply,ProductLattice.join_zero,zero_add]; rfl

theorem norm (b : Tip) (h : 0 < r) (u : ℝ) (q : C2)
    (j : r * Real.sqrt (flatNorm q) ≤ coreRadius) :
    ρ (corner b r u q) = r * Real.sqrt (flatNorm q) := by
  rw [←Horizon.sqrt_scale h]
  apply (above b r u q).rho.2
  rw [Horizon.sqrt_scale h]; exact j.trans Outer.core_injective

def displacement (D : ℕ → ℝ) (H : ℕ → E → C2) (x : E) (i : ℕ) (y : E) :=
  flat (D i • (H i y - H i x), y 0 - x 0)

omit [FlatShape] in
theorem displaced (h : Profile p x H q) (u : Tendsto R p (𝓝 r)) :
    Profile p x (displacement R H x) 0 := by
  let f : (C2 × C2) × ℝ × E → E := fun m =>
    flat (m.2.1 • (m.1.1 - m.1.2),m.2.2 0 - x 0)
  have j : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have w := ((h.prod (Profile.const x h.at_center)).prod
    ((Profile.const x u).prod (Profile.fixed (p : Filter ℕ) x))).comp j.contDiffAt
  rw [show f ((q,q),r,x) = 0 by simp [f]] at w
  exact w

end Ricci5.Rescaling
