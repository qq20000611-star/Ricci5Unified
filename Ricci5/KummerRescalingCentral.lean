import Ricci5.KummerRescalingRelative

/-! # Uniform estimates on a normalized affine patch strictly inside the observed range -/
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

include m

theorem Anchor.read (h : ∀ᶠ i in p, Centered W₀ σ δ θ z H i₀ d₀ C i)
    (d : Profile p z.2 H q) (b : Bool) (j : J) :
    Good p T L.p.α z b (near W₀ C σ δ z H b j) :=
  profile_read (W₀:=W₀) (fun i => .inr (C i)) m.pos m.timed (h.mono fun _ g => g.time)
    (Centered.rate h m.scale) (inset_profile d (Centered.rate h m.scale) (shrink L)) b j

theorem Anchor.cost_limit (h : ∀ᶠ i in p, Centered W₀ σ δ θ z H i₀ d₀ C i) :
    ∃ s, Tendsto (fun i => g₀ i / (C i).gain c) p (𝓝 s) := by
  obtain ⟨M,b⟩ := m.cost
  obtain ⟨s,_,u⟩ := ultra_compact (p:=p) (u:=fun i => g₀ i / (C i).gain c)
    (isCompact_Icc (a:=-M) (b:=M)) (by
      filter_upwards [h,b] with i d a
      rw [Core.gain,d.mass_eq,d.clock_eq,show g₀ i / (mass W₀ σ δ θ z i / clock L σ δ θ z i^(c+1)) = _ by
        exact div_div_eq_mul_div _ _ _]
      exact abs_le.mp a)
  exact ⟨s,u⟩

theorem Anchor.central (h : Profile p z.2 H q) (d : ‖q‖ < 4) (i₀ : Tip) (d₀ : Bool) :
    Estimate W₀ T σ δ θ g₀ (mass W₀ σ δ θ z) H i₀ d₀ z := by
  obtain ⟨C,u⟩ := m.pick h d i₀ d₀
  obtain ⟨s,g⟩ := m.cost_limit u
  intro b j
  have r := ((factor_cont b).continuousAt.tendsto.comp (Centered.rate u m.scale)).mul g
  apply ((m.read u h b j).factor r L.p.holder m.pos).congr
  filter_upwards [joint_fst.eventually u,chart_entry (collapse W₀ σ δ θ z) h T]
    with y f a
  rw [f.eval a]
  let A := C y.1
  have e := A.admits.pos
  have p := A.gain_pos c
  change factor b (δ y.1/A.radius)*(g₀ y.1/A.gain c)*(factor b A.radius*(A.gain c*_)) =
    factor b (δ y.1)*g₀ y.1*_
  rw [factor_div]
  have j := factor_pos b e
  field_simp

end Ricci5.Rescaling
