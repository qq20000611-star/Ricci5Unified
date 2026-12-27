import Ricci5.KummerRescalingCore

/-! # Uniform jets and forcing on all enlarged core measurements -/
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

theorem core_good (C : ∀ i, Core (W₀.index i)) (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2)
    (b : Bool) (j : J) :
    Good p 1 L.p.α z b (values W₀ (fun i => .inr (C i)) b j) := by
  obtain ⟨r,m⟩ := core (W₀:=W₀) C h d
  obtain ⟨i₀,h₁⟩ := (Ultrafilter.eventually_exists_iff (f:=p)
    (P:=fun b' n => (C n).b = b')).mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨d₀,h₂⟩ := (Ultrafilter.eventually_exists_iff (f:=p)
    (P:=fun d' n => (C n).d = d')).mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨o,q,a⟩ := Core.extract p W₀.small C
  have t : Profile p z.2 (fun i y => (C i).p+shrink L • lateral y)
      (q+shrink L • lateral z.2) := by
    refine .mk (fun u y => u+shrink L • lateral y) a.plane ?_
    unfold lateral Function.uncurry; fun_prop
  have k := (m.scale.div_const (shrink L))
  have v := m.resize t (R:=fun i => (C i).mass) (a:=r/shrink L) (by
    apply k.congr'
    filter_upwards with i
    rw [Core.radius]
    have := shrink_pos L
    field_simp) (div_pos m.positive (shrink_pos L)) i₀ d₀
  apply (v b j).congr
  filter_upwards [joint_fst.eventually h₁,joint_fst.eventually h₂] with y e₁ e₂
  change _ = factor b (C y.1).radius * (C y.1).read c (quantity W₀ b y.1) j y.2
  rw [normed,e₁,e₂,field,mul_assoc]

end Ricci5.Rescaling
