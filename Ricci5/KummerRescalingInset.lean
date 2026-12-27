import Ricci5.KummerRescalingVia

/-! # Relative coordinates for a moving normalized affine map -/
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

def inset (κ : ℝ) (x : E) (H : ℕ → E → C2) (D : ℕ → ℝ) (i : ℕ) (y : E) :=
  flat (κ⁻¹ • (H i y - H i x),D i*(y 0 - x 0))

omit [FlatShape] in
theorem inset_profile {D : ℕ → ℝ} (h : Profile p x H q) (v : Tendsto D p (𝓝 r)) (κ : ℝ) :
    Profile p x (inset κ x H D) 0 := by
  let f : (C2 × C2) × ℝ × E → E :=
    fun m => flat (κ⁻¹ • (m.1.1-m.1.2),m.2.1*(m.2.2 0 - x 0))
  have regular : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have k := ((h.prod (Profile.const x h.at_center)).prod
    ((Profile.const x v).prod (Profile.fixed (p : Filter ℕ) x))).comp regular.contDiffAt
  rw [show f ((q,q),r,x) = 0 by simp [f]] at k
  exact k

omit [FlatShape] in
theorem expand (h : 0 < κ) (H : ℕ → E → C2) (D : ℕ → ℝ) (i : ℕ) (x y : E) :
    H i x + κ • lateral (inset κ x H D i y) = H i y := by
  simp only [inset,lateral,flat.symm_apply_apply,smul_inv_smul₀ h.ne',add_sub_cancel]

omit [FlatShape] in
theorem circle (h : 0 < a) (k : Circle.exp t = Circle.exp (angle u r z))
    (H : ℕ → E → C2) {D : ℕ → ℝ} (eq : D n₀ = r/a) (y : E) :
    Circle.exp (t+a*(inset κ z.2 H D n₀ y) 0) = Circle.exp (u+r*y 0) := by
  have g : (inset κ z.2 H D n₀ y) 0 = r/a*(y 0-z.2 0) := by
    rw [inset,eq]; rfl
  rw [g,Circle.exp_add,k,←Circle.exp_add,←mul_assoc,mul_div_cancel₀ _ h.ne',Microscope.angle]
  congr 1
  ring

def shift {B : ℕ → Stage L} (C : ∀ i, Core (B i)) (z : Y) (H : ℕ → E → C2) (δ : ℕ → ℝ) :=
  inset (shrink L) z.2 H (fun i => δ i/(C i).radius)

end Ricci5.Rescaling
