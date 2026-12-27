import Ricci5.KummerRescalingLine

/-! # Uniform axial windows at all radii up to five times the opening -/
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

include m
theorem Anchor.short (h : ∀ᶠ i in p, R i ≤ 5*Real.sqrt (mass W₀ σ δ θ z i)) :
    ∀ᶠ i in p, R i ≤ clock L σ δ θ z i := by
  have d := ((L.price_zero (d:=1/2) (by norm_num) 1).comp W₀.small).const_mul 2
  rw [mul_zero] at d
  filter_upwards [m.timed.center,d.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/5)),h]
    with i a t j
  let f : Microscope.Focus (W₀.index i) := ⟨_,angle (θ i) (δ i) z,a⟩
  apply j.trans
  change 5*Real.sqrt f.mass ≤ f.size
  linarith only [f.less,(div_le_iff₀ f.long).mp (f.root_bound.trans t)]

theorem Anchor.radial (h : Tendsto q₀ p (𝓝 q))
    (lo : ∀ᶠ i in p, mass W₀ σ δ θ z i ≤ R i)
    (hi : ∀ᶠ i in p, R i ≤ 5*Real.sqrt (mass W₀ σ δ θ z i))
    (far : Tendsto (fun i => mass W₀ σ δ θ z i / R i) p (𝓝 0) → radiusSq q = 1)
    (i₀ : Tip) (d₀ : Bool) :
    Estimate W₀ T σ δ θ (rent W₀ σ δ θ g₀ R z) R (fun i _ => q₀ i) i₀ d₀ z := by
  let a := mass W₀ σ δ θ z
  have j (i) : 0 < a i := Rescaling.positive _ _ _ _ _ _
  have k : ∀ᶠ i in p, 0 < R i := lo.mono fun i d => (j i).trans_le d
  obtain ⟨s,t,u⟩ := ultra_compact (p:=p) (u:=fun i => a i/R i)
    (isCompact_Icc (a:=0) (b:=1)) (by
      filter_upwards [k,lo] with i e d
      exact ⟨div_nonneg (j i).le e.le,(div_le_one e).mpr d⟩)
  rcases t.1.eq_or_lt with b|b
  · subst s
    have d := ((collapse W₀ σ δ θ z).sqrt).const_mul 5
    rw [Real.sqrt_zero,mul_zero] at d
    have f : Shell W₀ σ δ θ R z :=
      ⟨k,squeeze_zero' (k.mono fun _ h => h.le) hi d,m.short hi,by
        filter_upwards [k,u.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i p h
        exact ((div_le_iff₀ p).mp h).trans (by linarith)⟩
    exact m.annulus f h (far u) i₀ d₀
  have d : Tendsto (fun i => R i/a i) p (𝓝 s⁻¹) := by simpa only [inv_div] using u.inv₀ b.ne'
  intro l j
  apply (((m.resize (Profile.const _ h) d (inv_pos.mpr b) i₀ d₀) l j).factor d
    L.p.holder m.pos).congr
  filter_upwards with y
  rw [field,field,rent]
  unfold a
  ring

end Ricci5.Rescaling
