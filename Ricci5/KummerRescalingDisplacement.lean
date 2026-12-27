import Ricci5.KummerRescalingCorner

/-! # Smooth changes of the spatial profile preserve the estimates -/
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
theorem Profile.pull {F : I → E → E} {f : I → Field} (k : Fraction α) (t : 0 < T)
    (h : Profile l z.2 F x) (e : Good l T α (z.1,x) b f) :
    Good l T α z b (fun i y => f i (y.1,F i y.2)) := by
  cases h with
  | mk φ d m =>
    have j : Lens.lands l T T (fun _ => 0) (fun _ => 1) z := by
      unfold Lens.lands
      simpa using (show ∀ᶠ y in joint l T z, y.2.1 ∈ Icc 0 T from
        joint_snd.eventually self_mem_nhdsWithin)
    have s := Lens.moving k d tendsto_const_nhds tendsto_const_nhds m j
    rw [zero_add,one_mul] at s
    apply (e.pull s k t).congr
    filter_upwards with y
    simp only [Lens.via,Function.comp_apply,Lens.move,Lens.Map.act,Lens.Map.clock,zero_add,one_mul]

theorem position (b : Tip) (v : 0 < s) (a u : ℝ) (x y : E) (q q' : C2) :
    corner b a (u+s*x 0) q + s • flat ((a/s) • (q'-q),y 0-x 0) =
      corner b a (u+s*y 0) q' := by
  rw [corner,corner,add_assoc,←map_smul,←map_add]
  apply congrArg (_ + ·)
  apply congrArg flat
  apply Prod.ext
  · change a • q + s • ((a/s) • (q'-q)) = a • q'
    rw [smul_smul,mul_div_cancel₀ _ v.ne',←smul_add,add_sub_cancel]
  change u+s*x 0 + s*(y 0 - x 0) = _
  ring

def centerAt (i₀ : Tip) (R θ δ : ℕ → ℝ) (H : ℕ → E → C2) (z : Y) (i : ℕ) :=
  corner i₀ (R i) (angle (θ i) (δ i) z) (H i z.2)

def point (i₀ : Tip) (σ R θ δ : ℕ → ℝ) (H : ℕ → E → C2) (i : ℕ) (z : Y) : Y :=
  (atTime (σ i) (δ i) z,centerAt i₀ R θ δ H z i)

theorem point_eq (i₀ : Tip) (σ R θ δ : ℕ → ℝ) (H : ℕ → E → C2) (z y : Y)
    (h : 0 < δ n₀) :
    (Lens.zoom (σ n₀) (δ n₀) (centerAt i₀ R θ δ H z n₀)).act
      (y.1,displacement (fun i => R i / δ i) H z.2 n₀ y.2) =
    point i₀ σ R θ δ H n₀ y :=
  Prod.ext rfl (position i₀ h _ _ z.2 y.2 _ _)

end Ricci5.Rescaling
